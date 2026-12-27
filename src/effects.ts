/**
 * Revertible Effects & Effect Iterators (Paper §3.1, Alg 1 + Fixes for #353, #421, Sync-Throw Idempotency).
 *
 * Zero runtime dependencies. Uses the Dafny-verified effect-phase guards in `src/kernel.ts`.
 */

import {
  canCompleteEffectTeardown,
  canStartEffectTeardown,
  shouldWaitSharedTeardown,
  type EffectRecord,
} from "./kernel.ts";

export type Awaitable<T> = T | PromiseLike<T>;

export type Disposer = () => Awaitable<void>;

export type EffectReturn =
  | void
  | Disposer
  | Iterable<Disposer | void>
  | AsyncIterable<Disposer | void>
  | PromiseLike<void | Disposer>;

export type EffectSetup = () => EffectReturn;

export interface AsyncDisposable {
  /** Revert this effect (idempotent; concurrent callers share the in-flight teardown promise). */
  (): Promise<void>;
  /** Resolves once the effect's setup phase has completed (or rejects if setup failed). */
  readonly ready: Promise<void>;
  /** True once disposal has completed (or started tearing down). */
  readonly disposed: boolean;
  /** Optional diagnostic label. */
  readonly label?: string;
}

export class EffectDisposalError extends Error {
  readonly errors: unknown[];
  constructor(errors: unknown[], message = "One or more effect disposers failed") {
    super(
      errors.length === 1 && errors[0] instanceof Error
        ? `${message}: ${errors[0].message}`
        : `${message} (${errors.length} errors)`,
    );
    this.name = "EffectDisposalError";
    this.errors = errors;
  }
}

function isObjectLike(v: unknown): v is Record<PropertyKey, unknown> {
  return (typeof v === "object" && v !== null) || typeof v === "function";
}

function isThenable(v: unknown): v is PromiseLike<unknown> {
  return isObjectLike(v) && typeof (v as { then?: unknown }).then === "function";
}

/** Drain a list of disposers in strict LIFO order (Paper Thm 16), collecting all errors. */
export async function drainDisposersLifo(disposers: Disposer[]): Promise<void> {
  const errors: unknown[] = [];
  while (disposers.length > 0) {
    const fn = disposers.pop()!;
    try {
      await fn();
    } catch (err) {
      errors.push(err);
    }
  }
  if (errors.length === 1) throw errors[0];
  if (errors.length > 1) throw new EffectDisposalError(errors);
}

export interface ManagedEffect {
  readonly record: EffectRecord;
  readonly dispose: AsyncDisposable;
  readonly label?: string;
}

export interface ManagedEffectHost {
  allocateEffectId(): number;
  registerRecord(record: EffectRecord): void;
  onEffectSettled(record: EffectRecord): void;
  onUnhandledError(error: unknown): void;
}

/**
 * Create and track a single revertible effect (plain function, async function,
 * sync generator iterator, or async generator iterator — Paper Def 8 & Def 17).
 *
 * Guarantees (verified via `src/kernel.ts` & `proofs/spatiotemporal_laws.dfy`):
 *   - Single teardown execution: inverses run at most once even under concurrent `dispose()` calls.
 *   - Shared teardown waiting (#353): concurrent callers await the same in-flight teardown promise.
 *   - Sync-throw idempotency: a synchronous throw in a disposer is captured into the shared teardown
 *     promise so later `dispose()` calls see the same failure without re-running inverses.
 *   - Partial-setup rollback: if a generator yields inverses and then throws or is disposed mid-flight,
 *     all inverses yielded so far revert in LIFO order.
 */
export function createManagedEffect(
  host: ManagedEffectHost,
  fiberId: number,
  setup: EffectSetup,
  label?: string,
  externalGuard?: () => boolean,
): ManagedEffect {
  const record: EffectRecord = {
    id: host.allocateEffectId(),
    fiberId,
    phase: "setup",
    teardownFailed: false,
  };
  host.registerRecord(record);

  const disposers: Disposer[] = [];
  let teardownPromise: Promise<void> | undefined;
  let aborted = false;

  const isArmed = () => !aborted && record.phase === "setup" && (!externalGuard || externalGuard());

  const collect = (value: unknown) => {
    if (typeof value === "function") {
      disposers.push(value as Disposer);
    } else if (value !== undefined && value !== null) {
      throw new TypeError(`Invalid effect return/yield value of type ${typeof value}`);
    }
  };

  let setupTask: Promise<void> | undefined;
  let syncSetupError: { value: unknown } | undefined;

  try {
    const out = setup();
    if (typeof out === "function") {
      collect(out);
      record.phase = "armed";
    } else if (out === undefined || out === null) {
      record.phase = "armed";
    } else if (isThenable(out)) {
      setupTask = Promise.resolve(out).then((resolved) => {
        collect(resolved);
        if (record.phase === "setup") record.phase = "armed";
      });
    } else if (isObjectLike(out) && Symbol.iterator in out) {
      const iter = (out as Iterable<Disposer | void>)[Symbol.iterator]();
      let done = false;
      try {
        while (isArmed()) {
          const step = iter.next();
          done = !!step.done;
          collect(step.value);
          if (done) break;
        }
      } finally {
        if (!done) iter.return?.();
      }
      if (record.phase === "setup") record.phase = "armed";
    } else if (isObjectLike(out) && Symbol.asyncIterator in out) {
      const iter = (out as AsyncIterable<Disposer | void>)[Symbol.asyncIterator]();
      setupTask = (async () => {
        let done = false;
        try {
          while (isArmed()) {
            const step = await iter.next();
            done = !!step.done;
            collect(step.value);
            if (done) break;
          }
        } finally {
          if (!done) await iter.return?.();
        }
        if (record.phase === "setup") record.phase = "armed";
      })();
    } else {
      throw new TypeError(`Invalid effect return value of type ${typeof out}`);
    }
  } catch (err) {
    syncSetupError = { value: err };
  }

  const runTeardown = async (): Promise<void> => {
    if (setupTask) {
      try {
        await setupTask;
      } catch {
        // Setup failure is already surfaced via `ready` / caller; still drain collected disposers.
      }
    }
    try {
      await drainDisposersLifo(disposers);
    } catch (err) {
      record.teardownFailed = true;
      throw err;
    } finally {
      if (canCompleteEffectTeardown(record)) {
        record.phase = "disposed";
      }
      host.onEffectSettled(record);
    }
  };

  const triggerDispose = (): Promise<void> => {
    if (shouldWaitSharedTeardown(record) && teardownPromise) {
      return teardownPromise;
    }
    if (record.phase === "disposed" && teardownPromise) {
      return teardownPromise;
    }
    if (!canStartEffectTeardown(record)) {
      return teardownPromise ?? Promise.resolve();
    }
    aborted = true;
    record.phase = "tearing_down";
    teardownPromise = runTeardown();
    // Prevent unhandled rejections if a caller fires `dispose()` without awaiting while still
    // propagating the exact rejection to anyone who DOES await `dispose()`.
    teardownPromise.catch(() => {});
    return teardownPromise;
  };

  // Synchronous setup threw: roll back any disposers already yielded (e.g. from a sync generator)
  // before rethrowing so the effect leaves zero leaked state and fiber unload waits for rollback.
  if (syncSetupError) {
    if (disposers.length > 0) {
      void triggerDispose().catch((e) => host.onUnhandledError(e));
    } else {
      record.phase = "disposed";
      host.onEffectSettled(record);
    }
    throw syncSetupError.value;
  }

  // Asynchronous setup failed: automatically revert collected inverses before settling.
  const ready = setupTask
    ? setupTask.then(
        () => {
          if (aborted && canStartEffectTeardown(record)) {
            return triggerDispose();
          }
        },
        async (err) => {
          if (canStartEffectTeardown(record)) {
            try {
              await triggerDispose();
            } catch (teardownErr) {
              host.onUnhandledError(teardownErr);
            }
          }
          throw err;
        },
      )
    : Promise.resolve();

  ready.catch(() => {});

  const disposeFn = (() => triggerDispose()) as AsyncDisposable;
  Object.defineProperties(disposeFn, {
    ready: { get: () => ready, enumerable: true },
    disposed: {
      get: () => record.phase === "disposed" || record.phase === "tearing_down",
      enumerable: true,
    },
    label: { value: label, enumerable: true },
  });

  return { record, dispose: disposeFn, label };
}
