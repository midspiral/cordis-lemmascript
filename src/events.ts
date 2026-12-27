/**
 * Scoped, Revertible Typed EventEmitter (`cordis-lemmascript`).
 *
 * Every listener registration (`on` / `once`) is tracked as a revertible effect on the
 * subscribing context's fiber, so unloading a component automatically unsubscribes all
 * its listeners without leaks.
 *
 * Dispatch modes:
 *   - `emit`      — synchronous broadcast; collects errors into `AggregateError`
 *   - `emitAsync` — concurrent async broadcast (`Promise.allSettled`); collects errors
 *   - `bail`      — synchronous ordered dispatch until first non-nullish return
 *   - `bailAsync` — sequential async dispatch until first non-nullish return
 *   - `cascade`   — around-middleware (`next()`) with duplicate-`next()` protection
 *   - `guard`     — monotonic deny-only security check (any `{ allow: false }` wins regardless of order)
 *
 * Zero runtime dependencies.
 */

import type { AsyncDisposable, Awaitable } from "./effects.ts";

export interface EventListenerOptions {
  /** Insert before existing listeners for the same event. */
  prepend?: boolean;
  /** Receive events across all isolation realms (ignoring `scopeKey`). */
  global?: boolean;
}

export type GuardDecision =
  | { allow: false; reason: string }
  | { allow: true }
  | void
  | undefined;

export interface EventSubscriberContext {
  effect(setup: () => () => void, label?: string): AsyncDisposable;
  realmOf(key: string): number;
  reportError?(error: unknown): void;
}

interface ListenerEntry {
  readonly id: number;
  readonly ctx: EventSubscriberContext;
  readonly realm: number;
  readonly global: boolean;
  readonly callback: (...args: any[]) => any;
  removed: boolean;
}

export interface EventEmitterOptions {
  /** Optional service/coeffect key used to filter events by isolation realm. */
  scopeKey?: string;
  /** Diagnostic label prefix for registered effect labels. */
  label?: string;
}

type EventFn = (...args: any[]) => any;

function rethrowErrors(name: PropertyKey, errors: unknown[]): void {
  if (errors.length === 0) return;
  if (errors.length === 1) throw errors[0];
  throw new AggregateError(errors, `Multiple listeners for event "${String(name)}" failed`);
}

export class EventEmitter<E extends { [K in keyof E]: EventFn } = Record<string, EventFn>> {
  private nextId = 1;
  private readonly listeners = new Map<PropertyKey, ListenerEntry[]>();
  private readonly scopeKey?: string;
  private readonly label: string;

  constructor(options: EventEmitterOptions = {}) {
    this.scopeKey = options.scopeKey;
    this.label = options.label ?? "events";
  }

  /**
   * Subscribe `listener` to event `name`, automatically unregistered when `ctx`'s fiber unloads.
   */
  on<K extends keyof E>(
    ctx: EventSubscriberContext,
    name: K,
    listener: E[K],
    options: EventListenerOptions = {},
  ): AsyncDisposable {
    const realm = this.scopeKey ? ctx.realmOf(this.scopeKey) : 0;
    return ctx.effect(() => {
      let bucket = this.listeners.get(name);
      if (!bucket) {
        bucket = [];
        this.listeners.set(name, bucket);
      }
      const entry: ListenerEntry = {
        id: this.nextId++,
        ctx,
        realm,
        global: !!options.global,
        callback: listener,
        removed: false,
      };
      if (options.prepend) {
        bucket.unshift(entry);
      } else {
        bucket.push(entry);
      }
      return () => {
        entry.removed = true;
        const list = this.listeners.get(name);
        if (!list) return;
        const idx = list.indexOf(entry);
        if (idx >= 0) list.splice(idx, 1);
        if (list.length === 0) this.listeners.delete(name);
      };
    }, `${this.label}.on(${String(name)})`);
  }

  /**
   * Subscribe a one-shot listener that unregisters itself upon its first invocation.
   */
  once<K extends keyof E>(
    ctx: EventSubscriberContext,
    name: K,
    listener: E[K],
    options: EventListenerOptions = {},
  ): AsyncDisposable {
    let fired = false;
    let registering = true;
    const dispose = this.on(
      ctx,
      name,
      ((...args: any[]) => {
        if (fired) return;
        fired = true;
        if (!registering) void dispose();
        return listener(...args);
      }) as E[K],
      options,
    );
    registering = false;
    if (fired) void dispose();
    return dispose;
  }

  /** Number of active listeners for `name` (or across all events if omitted). */
  listenerCount(name?: keyof E): number {
    if (name !== undefined) return this.listeners.get(name)?.length ?? 0;
    let total = 0;
    for (const list of this.listeners.values()) total += list.length;
    return total;
  }

  private resolve(name: PropertyKey, scopeCtx?: EventSubscriberContext): ListenerEntry[] {
    const bucket = this.listeners.get(name);
    if (!bucket || bucket.length === 0) return [];
    const targetRealm = this.scopeKey && scopeCtx ? scopeCtx.realmOf(this.scopeKey) : undefined;
    return bucket.filter(
      (entry) => !entry.removed && (entry.global || targetRealm === undefined || entry.realm === targetRealm),
    );
  }

  /** Synchronous broadcast to all matching listeners. */
  emit<K extends keyof E>(name: K, ...args: Parameters<E[K]>): void {
    this.emitIn(undefined, name, ...args);
  }

  /** Realm-scoped synchronous broadcast. */
  emitIn<K extends keyof E>(
    scopeCtx: EventSubscriberContext | undefined,
    name: K,
    ...args: Parameters<E[K]>
  ): void {
    const entries = this.resolve(name, scopeCtx);
    const errors: unknown[] = [];
    for (const entry of entries) {
      if (entry.removed) continue;
      try {
        const res = entry.callback(...args);
        if (res && typeof res === "object" && typeof (res as PromiseLike<unknown>).then === "function") {
          Promise.resolve(res).catch((err) => entry.ctx.reportError?.(err));
        }
      } catch (err) {
        errors.push(err);
      }
    }
    rethrowErrors(name, errors);
  }

  /** Concurrent async broadcast (`Promise.allSettled`) to all matching listeners. */
  async emitAsync<K extends keyof E>(name: K, ...args: Parameters<E[K]>): Promise<void> {
    return this.emitAsyncIn(undefined, name, ...args);
  }

  /** Realm-scoped concurrent async broadcast. */
  async emitAsyncIn<K extends keyof E>(
    scopeCtx: EventSubscriberContext | undefined,
    name: K,
    ...args: Parameters<E[K]>
  ): Promise<void> {
    const entries = this.resolve(name, scopeCtx);
    const settled = await Promise.allSettled(
      entries.map(async (entry) => {
        if (!entry.removed) return entry.callback(...args);
      }),
    );
    const errors = settled
      .filter((r): r is PromiseRejectedResult => r.status === "rejected")
      .map((r) => r.reason);
    rethrowErrors(name, errors);
  }

  /** Synchronous ordered dispatch stopping at the first non-nullish return value. */
  bail<K extends keyof E>(name: K, ...args: Parameters<E[K]>): ReturnType<E[K]> | undefined {
    return this.bailIn(undefined, name, ...args);
  }

  /** Realm-scoped synchronous bail dispatch. */
  bailIn<K extends keyof E>(
    scopeCtx: EventSubscriberContext | undefined,
    name: K,
    ...args: Parameters<E[K]>
  ): ReturnType<E[K]> | undefined {
    const entries = this.resolve(name, scopeCtx);
    for (const entry of entries) {
      if (entry.removed) continue;
      const out = entry.callback(...args);
      if (out !== undefined && out !== null) return out as ReturnType<E[K]>;
    }
    return undefined;
  }

  /** Sequential async dispatch stopping at the first non-nullish return value. */
  async bailAsync<K extends keyof E>(
    name: K,
    ...args: Parameters<E[K]>
  ): Promise<Awaited<ReturnType<E[K]>> | undefined> {
    return this.bailAsyncIn(undefined, name, ...args);
  }

  /** Realm-scoped sequential async bail dispatch. */
  async bailAsyncIn<K extends keyof E>(
    scopeCtx: EventSubscriberContext | undefined,
    name: K,
    ...args: Parameters<E[K]>
  ): Promise<Awaited<ReturnType<E[K]>> | undefined> {
    const entries = this.resolve(name, scopeCtx);
    for (const entry of entries) {
      if (entry.removed) continue;
      const out = await entry.callback(...args);
      if (out !== undefined && out !== null) return out as Awaited<ReturnType<E[K]>>;
    }
    return undefined;
  }

  /**
   * Around-middleware (`next()`) dispatch with strict duplicate-`next()` protection.
   * Listeners receive `(...args, next)`. Calling `next()` invokes the next listener,
   * ending with `inner()`; omitting `next()` short-circuits the chain.
   */
  cascade<K extends keyof E>(name: K, ...args: Parameters<E[K]>): ReturnType<E[K]> {
    return this.cascadeIn(undefined, name, ...args);
  }

  /** Realm-scoped around-middleware dispatch. */
  cascadeIn<K extends keyof E>(
    scopeCtx: EventSubscriberContext | undefined,
    name: K,
    ...args: Parameters<E[K]>
  ): ReturnType<E[K]> {
    const entries = this.resolve(name, scopeCtx);
    const inner = args[args.length - 1] as () => ReturnType<E[K]>;
    const payload = args.slice(0, -1);
    let idx = 0;

    const dispatch = (): ReturnType<E[K]> => {
      while (idx < entries.length && entries[idx].removed) idx++;
      const entry = entries[idx++];
      if (!entry) return inner();
      let called = false;
      const next = () => {
        if (called) throw new Error(`next() called multiple times in cascade("${String(name)}")`);
        called = true;
        return dispatch();
      };
      return entry.callback(...payload, next);
    };

    return dispatch();
  }

  /**
   * Monotonic deny-only guard dispatch: evaluates every matching listener and denies
   * if ANY listener returns `{ allow: false, reason }`. Registration order can never
   * weaken an earlier denial.
   */
  async guard<K extends keyof E>(
    name: K,
    ...args: Parameters<E[K]>
  ): Promise<{ allow: true } | { allow: false; reason: string; denials: string[] }> {
    return this.guardIn(undefined, name, ...args);
  }

  /** Realm-scoped monotonic deny-only guard dispatch. */
  async guardIn<K extends keyof E>(
    scopeCtx: EventSubscriberContext | undefined,
    name: K,
    ...args: Parameters<E[K]>
  ): Promise<{ allow: true } | { allow: false; reason: string; denials: string[] }> {
    const entries = this.resolve(name, scopeCtx);
    const denials: string[] = [];
    for (const entry of entries) {
      if (entry.removed) continue;
      const decision = (await entry.callback(...args)) as GuardDecision;
      if (decision && typeof decision === "object" && "allow" in decision && decision.allow === false) {
        denials.push(decision.reason);
      }
    }
    if (denials.length > 0) {
      return { allow: false, reason: denials[0], denials };
    }
    return { allow: true };
  }
}
