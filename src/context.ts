/**
 * Spatiotemporal Composability Runtime: `Context` & `Fiber` (`cordis-lemmascript`).
 *
 * Built directly from the formal calculus of Shi, Zhang, Cui (arXiv:2608.25512) and
 * driven at every lifecycle, binding, isolation, and effect transition by the
 * Dafny-verified pure kernel in `src/kernel.ts`.
 *
 * Key design choices (differing deliberately from `cordis/packages/core`):
 *   - Zero JS `Proxy` traps and zero prototype-chain mutations (`isolate`/`intercept` use
 *     immutable `Map`s, eliminating Cordis's stale-realm `locate()` bug by construction).
 *   - Explicit typed dependencies passed to `apply(ctx, deps, config)` AND runtime-checked
 *     `ctx.require(key)` backed by the fiber's frozen committed view `omega` (Paper Alg 6).
 *   - Shared idempotent async effect teardown (#353) and microtask drain barrier (#421).
 *   - Staged transactional `ctx.replace(oldComp, newComp, { gate })` with automatic rollback.
 *   - Zero runtime dependencies — works in Node, Bun, Deno, browsers, and Cloudflare Workers.
 */

import {
  createManagedEffect,
  type AsyncDisposable,
  type Awaitable,
  type EffectReturn,
  type EffectSetup,
  type ManagedEffect,
  type ManagedEffectHost,
} from "./effects.ts";
import { EventEmitter, type EventSubscriberContext } from "./events.ts";
import {
  canBeginDrainEffects,
  canBeginLoad,
  canCompleteUnload,
  canDivertLoad,
  canFinishLoad,
  canInsertFiber,
  canLeaveActive,
  canProvideBinding,
  canRegisterEffect,
  canRemoveFiber,
  canRetireFiber,
  fiberPrecedes,
  isInertialPhase,
  isInstalledPhase,
  isLivePhase,
  isReadyPhase,
  locateServiceWalk,
  type BindingRecord,
  type EffectRecord,
  type FiberPhase,
  type FiberRecord,
  type ScopedKey,
  type ViewEntry,
} from "./kernel.ts";

// =========================================================================
// Errors
// =========================================================================

export type CordisErrorCode =
  | "NOT_LIVE"
  | "DISPOSED"
  | "PENDING"
  | "UNDECLARED_ACCESS"
  | "INACTIVE_ACCESS"
  | "DUPLICATE_PROVISION"
  | "INVALID_COMPONENT"
  | "ADMISSION_REJECTED"
  | "UPDATE_SUPERSEDED";

export class CordisError extends Error {
  readonly code: CordisErrorCode;
  readonly missing?: readonly string[];

  constructor(code: CordisErrorCode, message: string, missing?: readonly string[]) {
    super(message);
    this.name = "CordisError";
    this.code = code;
    this.missing = missing;
  }
}

// =========================================================================
// Public Types
// =========================================================================

export type ServiceMap = Record<string, any>;

export type AdmissionVerdict =
  | { ok: true; details?: string }
  | { ok: false; reason: string };

export type AdmissionGate<T = unknown> = (candidate: T) => Awaitable<AdmissionVerdict>;

export interface ProvideOptions<S extends ServiceMap = ServiceMap> {
  /** Optional availability predicate evaluated in each dependent fiber's context (`[Service.check]`). */
  check?: (dependentCtx: Context<S>) => boolean;
}

export interface ComponentObject<
  S extends ServiceMap = ServiceMap,
  Deps extends readonly (keyof S & string)[] = readonly (keyof S & string)[],
  Cfg = void,
  Inst = void,
> {
  readonly name?: string;
  /** Coeffect specification `d`: services required before this component activates. */
  readonly inject?: Deps;
  /** Optional static declaration of keys `p` this component provides (used for cycle checks & disjointness). */
  readonly provides?: readonly (keyof S & string)[];
  /** Optional configuration validator (sync or async); throw to reject invalid config. */
  readonly validate?: (raw: unknown) => Awaitable<Cfg>;
  /**
   * Component body (effect function / iterator, Paper Def 48).
   * Receives:
   *   - `ctx`: child context bound to this fiber
   *   - `deps`: frozen committed view `omega` typed as `Pick<S, Deps[number]>`
   *   - `config`: validated configuration
   * May return a disposer, promise of disposer, sync/async generator of disposers, or `{ value, dispose }`.
   */
  apply(
    ctx: Context<S>,
    deps: Readonly<Pick<S, Deps[number]>>,
    config: Cfg,
  ): EffectReturn | PromiseLike<void | { value?: Inst; dispose?: () => Awaitable<void> }> | { value?: Inst; dispose?: () => Awaitable<void> };
}

export type ComponentFn<
  S extends ServiceMap = ServiceMap,
  Cfg = void,
> = ((ctx: Context<S>, config: Cfg) => EffectReturn) & {
  name?: string;
  inject?: readonly (keyof S & string)[];
  provides?: readonly (keyof S & string)[];
  validate?: (raw: unknown) => Awaitable<Cfg>;
};

export type Component<
  S extends ServiceMap = ServiceMap,
  Deps extends readonly (keyof S & string)[] = readonly (keyof S & string)[],
  Cfg = any,
  Inst = any,
> = ComponentObject<S, Deps, Cfg, Inst> | ComponentFn<S, Cfg>;

/** Helper for defining strongly typed components with full contextual inference of `ctx`, `deps`, and `config`. */
export function defineComponent<
  S extends ServiceMap,
  const Deps extends readonly (keyof S & string)[] = readonly [],
  Cfg = void,
  Inst = void,
>(component: ComponentObject<S, Deps, Cfg, Inst>): ComponentObject<S, Deps, Cfg, Inst> {
  return component;
}

export type FiberSnapshot<T = unknown> =
  | { state: "inactive"; missing: string[] }
  | { state: "loading" }
  | { state: "active"; value: T }
  | { state: "updating"; value: T }
  | { state: "unloading" }
  | { state: "failed"; reason: unknown }
  | { state: "disposed" };

export interface ReplaceOptions<S extends ServiceMap = ServiceMap> {
  /** Optional pre-activation gate (e.g., proof-carrying witness verifier) checked BEFORE touching live fibers. */
  gate?: AdmissionGate<Component<S, any, any, any>>;
  /** Automatically roll back to the previous component if the replacement fails to load (default `true`). */
  rollbackOnFailure?: boolean;
}

export interface ReplaceResult {
  readonly ok: boolean;
  readonly stage: "committed" | "rejected_gate" | "rolled_back" | "noop";
  readonly replaced: number;
  readonly reason?: string;
}

export interface RegistryEvents<S extends ServiceMap = ServiceMap> {
  fiber(fiber: Fiber<S, unknown>): void;
  status(fiber: Fiber<S, unknown>, prev: FiberPhase, next: FiberPhase): void;
  service(key: string, realm: number, value: unknown): void;
  error(fiber: Fiber<S, unknown>, error: unknown): void;
}

export interface FiberUpdateEvents<Cfg = any> {
  update(config: Cfg, next: () => Awaitable<void>): Awaitable<void>;
}

// =========================================================================
// Internal Runtime State (One Shared Kernel State Per Context Tree)
// =========================================================================

interface BindingEntry<S extends ServiceMap> {
  readonly record: BindingRecord;
  readonly value: unknown;
  readonly check?: (dependentCtx: Context<S>) => boolean;
  readonly releaseWaiters: Set<() => void>;
  withdrawn: boolean;
}

interface PendingUpdate {
  raw: unknown;
  status: "pending" | "fulfilled" | "rejected";
  value?: unknown;
  resolve: () => void;
  reject: (err: unknown) => void;
  promise: Promise<void>;
}

interface NormalizedComponent<S extends ServiceMap> {
  readonly identity: object | Function;
  readonly name: string;
  readonly inject: readonly string[];
  readonly provides: readonly string[];
  readonly validate?: (raw: unknown) => Awaitable<any>;
  readonly run: (ctx: Context<S>, deps: Record<string, unknown>, config: any) => any;
}

function normalizeComponent<S extends ServiceMap>(comp: Component<S, any, any, any>): NormalizedComponent<S> {
  if (typeof comp === "function") {
    return {
      identity: comp,
      name: comp.name || "anonymous",
      inject: comp.inject ? [...comp.inject] : [],
      provides: comp.provides ? [...comp.provides] : [],
      validate: comp.validate,
      run: (ctx, _deps, cfg) => comp(ctx, cfg),
    };
  }
  if (comp && typeof comp === "object" && typeof comp.apply === "function") {
    return {
      identity: comp,
      name: comp.name || "component",
      inject: comp.inject ? [...comp.inject] : [],
      provides: comp.provides ? [...comp.provides] : [],
      validate: comp.validate,
      run: (ctx, deps, cfg) => comp.apply(ctx, deps as any, cfg),
    };
  }
  throw new CordisError("INVALID_COMPONENT", "Component must be a function or an object with apply(ctx, deps, config)");
}

function bindingSlotKey(key: string, realm: number): string {
  return `${realm}:${key}`;
}

class RuntimeStore<S extends ServiceMap> implements ManagedEffectHost {
  nextFiberId = 1;
  nextEffectId = 1;
  nextRealmId = 1;

  readonly realmIds = new Map<symbol, number>();
  readonly fibers: FiberRecord[] = [];
  readonly bindings: BindingRecord[] = [];
  readonly effects: EffectRecord[] = [];

  readonly fiberMap = new Map<number, Fiber<S, any>>();
  readonly bindingEntries = new Map<string, BindingEntry<S>>();
  readonly componentAliases = new WeakMap<object | Function, NormalizedComponent<S>>();
  readonly fibersByComponent = new Map<object | Function, Set<Fiber<S, any>>>();

  readonly events = new EventEmitter<RegistryEvents<S>>({ label: "registry" });
  readonly rootCtx: Context<S>;

  constructor() {
    const rootRecord: FiberRecord = {
      id: 0,
      parentId: -1,
      inject: [],
      provides: [],
      retired: false,
      failed: false,
      phase: "active",
      committed: [],
      activeTasks: 0,
    };
    this.fibers.push(rootRecord);
    const rootFiber = new Fiber<S, void>(this, rootRecord, null, null, undefined);
    this.fiberMap.set(0, rootFiber);
    this.rootCtx = rootFiber.ctx;
  }

  allocateRealmId(sym?: symbol): number {
    if (sym) {
      const existing = this.realmIds.get(sym);
      if (existing !== undefined) return existing;
      const id = this.nextRealmId++;
      this.realmIds.set(sym, id);
      return id;
    }
    return this.nextRealmId++;
  }

  allocateEffectId(): number {
    return this.nextEffectId++;
  }

  registerRecord(record: EffectRecord): void {
    this.effects.push(record);
  }

  onEffectSettled(record: EffectRecord): void {
    const idx = this.effects.indexOf(record);
    if (idx >= 0) this.effects.splice(idx, 1);
    const fiber = this.fiberMap.get(record.fiberId);
    fiber?._notifyInternalWaiters();
  }

  onUnhandledError(error: unknown): void {
    this.reportError(this.fiberMap.get(0)!, error);
  }

  reportError(fiber: Fiber<S, any>, error: unknown): void {
    try {
      this.events.emit("error", fiber, error);
    } catch {
      // Never re-enter error reporting recursively
    }
  }

  forwardComponent(comp: Component<S, any, any, any>): NormalizedComponent<S> {
    let norm = normalizeComponent(comp);
    const seen = new Set<object | Function>();
    while (this.componentAliases.has(norm.identity) && !seen.has(norm.identity)) {
      seen.add(norm.identity);
      norm = this.componentAliases.get(norm.identity)!;
    }
    return norm;
  }

  getBindingEntry(key: string, realm: number): BindingEntry<S> | undefined {
    return this.bindingEntries.get(bindingSlotKey(key, realm));
  }

  /** Notify all fibers declaring `(key, realm)` that the binding or its provider's readiness changed. */
  notifyScopedKey(key: string, realm: number): void {
    const snapshot = [...this.fiberMap.values()];
    for (const fiber of snapshot) {
      if (fiber.id === 0) continue;
      if (fiber._declaresScopedKey(key, realm)) {
        fiber._refresh();
      }
    }
    const entry = this.getBindingEntry(key, realm);
    const readyVal = entry && isReadyPhase(this.fiberMap.get(entry.record.providerId)?.state ?? "disposed")
      ? entry.value
      : undefined;
    try {
      this.events.emit("service", key, realm, readyVal);
    } catch (err) {
      this.reportError(this.fiberMap.get(0)!, err);
    }
  }

  /** Notify all fibers waiting for dependents to leave `installed` (Paper Def 54 guard release). */
  wakeReliedWaiters(): void {
    for (const fiber of this.fiberMap.values()) {
      fiber._notifyInternalWaiters();
    }
    for (const entry of this.bindingEntries.values()) {
      if (entry.withdrawn) {
        for (const w of [...entry.releaseWaiters]) w();
      }
    }
  }

  /** Try to remove any retired, uninstalled, childless, binding-free fibers (`O-Remove`). */
  garbageCollectRetired(): void {
    let removedAny = true;
    while (removedAny) {
      removedAny = false;
      for (let i = this.fibers.length - 1; i >= 0; i--) {
        const rec = this.fibers[i];
        if (canRemoveFiber(this.fibers, this.bindings, rec)) {
          this.fibers.splice(i, 1);
          const fiber = this.fiberMap.get(rec.id);
          if (fiber) {
            fiber._markRemovedFromRegistry();
          }
          removedAny = true;
        }
      }
    }
  }

  /** Detect any cycle in the precedence graph `a < b` (Paper Def 72 & §6.5). */
  findPrecedenceCycle(): number[] | null {
    const state = new Map<number, 0 | 1 | 2>(); // 0=unvisited, 1=visiting, 2=done
    const stack: number[] = [];

    const dfs = (u: FiberRecord): number[] | null => {
      state.set(u.id, 1);
      stack.push(u.id);
      for (const v of this.fibers) {
        if (!fiberPrecedes(u, v)) continue;
        const st = state.get(v.id) ?? 0;
        if (st === 1) {
          const start = stack.indexOf(v.id);
          return [...stack.slice(start), v.id];
        }
        if (st === 0) {
          const cyc = dfs(v);
          if (cyc) return cyc;
        }
      }
      stack.pop();
      state.set(u.id, 2);
      return null;
    };

    for (const f of this.fibers) {
      if ((state.get(f.id) ?? 0) === 0) {
        const cyc = dfs(f);
        if (cyc) return cyc;
      }
    }
    return null;
  }

  /** Wait until every fiber in the registry settles out of inertial phases. */
  async quiesce(): Promise<void> {
    while (true) {
      const pending: Promise<void>[] = [];
      for (const fiber of this.fiberMap.values()) {
        const inertia = fiber._getInertia();
        if (inertia) pending.push(inertia);
      }
      if (pending.length === 0) return;
      await Promise.all(pending);
    }
  }
}

// =========================================================================
// Fiber (Component Instantiation & Inertial Lifecycle State Machine)
// =========================================================================

export class Fiber<S extends ServiceMap = ServiceMap, T = unknown> {
  readonly id: number;
  readonly ctx: Context<S>;
  readonly parent: Context<S> | null;
  readonly updateEvents = new EventEmitter<FiberUpdateEvents>({ label: "fiber" });

  private readonly store: RuntimeStore<S>;
  private readonly record: FiberRecord;
  private component: NormalizedComponent<S> | null;
  private rawConfig: unknown;
  private validatedConfig: unknown;
  private configValidated = false;
  private failureReason: unknown;
  private instanceValue: T | undefined;

  private readonly committedValues = new Map<string, unknown>();
  private readonly managedEffects = new Set<ManagedEffect>();
  private readonly providedSlots = new Set<string>();
  private readonly internalWaiters = new Set<() => void>();
  private readonly pendingUpdates: PendingUpdate[] = [];
  private controller: AbortController | undefined;
  private inertia: Promise<void> | undefined;
  private epoch = 0;
  private disposed = false;
  private parentEffectDispose: AsyncDisposable | undefined;

  /** @internal */
  constructor(
    store: RuntimeStore<S>,
    record: FiberRecord,
    parent: Context<S> | null,
    component: NormalizedComponent<S> | null,
    rawConfig: unknown,
  ) {
    this.store = store;
    this.record = record;
    this.id = record.id;
    this.parent = parent;
    this.component = component;
    this.rawConfig = rawConfig;
    this.ctx = parent
      ? parent._deriveForFiber(this)
      : new Context<S>(store, this, new Map(), new Map());

    if (component) {
      let set = store.fibersByComponent.get(component.identity);
      if (!set) {
        set = new Set();
        store.fibersByComponent.set(component.identity, set);
      }
      set.add(this);
    }
  }

  get name(): string {
    if (this.component) return this.component.name;
    return this.id === 0 ? "root" : `fiber#${this.id}`;
  }

  get state(): FiberPhase {
    return this.record.phase;
  }

  get isLive(): boolean {
    return isLivePhase(this.record.phase);
  }

  get isReady(): boolean {
    return isReadyPhase(this.record.phase);
  }

  get isDisposed(): boolean {
    return this.disposed || this.record.retired;
  }

  get config(): unknown {
    return this.rawConfig;
  }

  get snapshot(): FiberSnapshot<T> {
    const st = this.record.phase;
    switch (st) {
      case "inactive": {
        const missing = this.record.inject
          .filter((sk) => !this._resolveReadyBinding(sk.key, sk.realm))
          .map((sk) => sk.key);
        return { state: "inactive", missing };
      }
      case "loading":
        return { state: "loading" };
      case "active":
        return { state: "active", value: this.instanceValue as T };
      case "updating":
        return { state: "updating", value: this.instanceValue as T };
      case "unloading":
        return { state: "unloading" };
      case "failed":
        return { state: "failed", reason: this.failureReason };
      case "disposed":
        return { state: "disposed" };
    }
  }

  /** AbortSignal that aborts as soon as this fiber starts unloading. */
  get signal(): AbortSignal {
    if (!this.isLive) return AbortSignal.abort();
    return (this.controller ??= new AbortController()).signal;
  }

  /** Throw `CordisError("NOT_LIVE")` if this fiber cannot currently accept effects or tasks. */
  assertLive(): void {
    if (!canRegisterEffect(this.record)) {
      throw new CordisError("NOT_LIVE", `Fiber "${this.name}" (#${this.id}) is not live (state=${this.record.phase})`);
    }
  }

  /** Subscribe an in-place update handler (`cascade` with `next()` to fall back to restart). */
  onUpdate(
    handler: (config: any, next: () => Awaitable<void>) => Awaitable<void>,
  ): AsyncDisposable {
    return this.updateEvents.on(this.ctx, "update", handler);
  }

  /**
   * Run an async task pinned to this fiber (RCU task pinning):
   * `L-Unload` waits for all active tasks to settle before draining fiber effects.
   */
  async task<R>(fn: () => Awaitable<R>): Promise<R> {
    this.assertLive();
    this.record.activeTasks++;
    try {
      return await fn();
    } finally {
      this.record.activeTasks--;
      this._notifyInternalWaiters();
    }
  }

  /** Wait for any in-flight inertial phase to finish and return the settled snapshot. */
  async settle(): Promise<FiberSnapshot<T>> {
    while (this.inertia) {
      await this.inertia;
    }
    return this.snapshot;
  }

  /**
   * Wait until this fiber settles and return its instance value if `active`,
   * or throw a typed `CordisError` (`FAILED` reason, `PENDING` with missing keys, or `DISPOSED`).
   */
  async ready(): Promise<T> {
    const snap = await this.settle();
    if (snap.state === "active") return snap.value;
    if (snap.state === "failed") throw snap.reason;
    if (snap.state === "inactive") {
      throw new CordisError(
        "PENDING",
        `Fiber "${this.name}" is pending missing services: ${snap.missing.join(", ")}`,
        snap.missing,
      );
    }
    throw new CordisError("DISPOSED", `Fiber "${this.name}" has been disposed`);
  }

  /** Restart this fiber with its current configuration. */
  async restart(): Promise<void> {
    if (this.isDisposed) throw new CordisError("DISPOSED", `Fiber "${this.name}" has been disposed`);
    this.record.failed = false;
    this.failureReason = undefined;
    this.epoch++;
    this._triggerUnloadOrReload();
    await this.settle();
  }

  /**
   * Submit a configuration update. Concurrent updates validate concurrently; the latest
   * valid update wins and supersedes earlier pending updates (`UPDATE_SUPERSEDED`).
   */
  update(nextRawConfig: unknown): Promise<void> {
    if (this.isDisposed) {
      return Promise.reject(new CordisError("DISPOSED", `Fiber "${this.name}" has been disposed`));
    }
    let resolve!: () => void;
    let reject!: (err: unknown) => void;
    const promise = new Promise<void>((res, rej) => {
      resolve = res;
      reject = rej;
    });
    promise.catch(() => {});

    const upd: PendingUpdate = {
      raw: nextRawConfig,
      status: "pending",
      resolve,
      reject,
      promise,
    };
    this.pendingUpdates.push(upd);
    void this._validatePendingUpdate(upd);
    return promise;
  }

  /** Retire and dispose this fiber (waits for dependents, tasks, and all effect teardowns). */
  async dispose(): Promise<void> {
    if (this.id === 0) {
      // Root disposal: gracefully tear down all direct effects & child fibers
      const effects = [...this.managedEffects].reverse();
      for (const eff of effects) {
        await eff.dispose();
      }
      await this.store.quiesce();
      return;
    }

    if (this.parentEffectDispose) {
      await this.parentEffectDispose();
      return;
    }

    await this._retireAndDrain();
  }

  // --- Internal Kernel-Driven Lifecycle Mechanics ---

  /** @internal */
  _attachParentEffect(dispose: AsyncDisposable): void {
    this.parentEffectDispose = dispose;
  }

  /** @internal */
  _getRecord(): FiberRecord {
    return this.record;
  }

  /** @internal */
  _getInertia(): Promise<void> | undefined {
    return this.inertia;
  }

  /** @internal */
  _notifyInternalWaiters(): void {
    for (const fn of [...this.internalWaiters]) fn();
  }

  /** @internal */
  _markRemovedFromRegistry(): void {
    if (this.component) {
      const set = this.store.fibersByComponent.get(this.component.identity);
      set?.delete(this);
      if (set && set.size === 0) this.store.fibersByComponent.delete(this.component.identity);
    }
  }

  /** @internal */
  _declaresScopedKey(key: string, realm: number): boolean {
    return this.record.inject.some((sk) => sk.key === key && sk.realm === realm);
  }

  /** @internal */
  _getCommittedValue(key: string, realm: number): { found: boolean; value: unknown } {
    const slot = bindingSlotKey(key, realm);
    if (this.committedValues.has(slot)) {
      return { found: true, value: this.committedValues.get(slot) };
    }
    return { found: false, value: undefined };
  }

  /** @internal */
  _registerEffect(setup: EffectSetup, label?: string, guard?: () => boolean): AsyncDisposable {
    this.assertLive();
    const managed = createManagedEffect(this.store, this.id, setup, label, guard);
    this.managedEffects.add(managed);
    // Clean set entry once settled
    const origDispose = managed.dispose;
    const wrapped = (async () => {
      try {
        await origDispose();
      } finally {
        this.managedEffects.delete(managed);
      }
    }) as AsyncDisposable;
    Object.defineProperties(wrapped, {
      ready: { get: () => origDispose.ready, enumerable: true },
      disposed: { get: () => origDispose.disposed, enumerable: true },
      label: { value: label, enumerable: true },
    });
    return wrapped;
  }

  /** @internal */
  _trackProvision(slot: string): void {
    this.providedSlots.add(slot);
  }

  /** @internal */
  _untrackProvision(slot: string): void {
    this.providedSlots.delete(slot);
  }

  /** @internal */
  _startInitialLifecycle(): void {
    try {
      this.store.events.emit("fiber", this);
    } catch (err) {
      this.store.reportError(this, err);
    }
    this._refresh();
  }

  /** @internal */
  async _retireAndDrain(): Promise<void> {
    if (!this.disposed) {
      this.disposed = true;
      if (canRetireFiber(this.store.fibers, this.id)) {
        this.record.retired = true;
      }
      for (const upd of this.pendingUpdates.splice(0)) {
        upd.reject(new CordisError("DISPOSED", `Fiber "${this.name}" disposed before update accepted`));
      }
      this.epoch++;
      this._refresh();
    }
    while (this.inertia) {
      await this.inertia;
    }
    if (!isInstalledPhase(this.record.phase) && this.record.phase !== "disposed") {
      this._setPhase("disposed");
    }
    this.store.garbageCollectRetired();
  }

  /** @internal */
  async _swapComponent(
    nextComp: NormalizedComponent<S>,
    injectScoped: ScopedKey[],
    providesScoped: ScopedKey[],
  ): Promise<void> {
    const prevComp = this.component;
    if (prevComp && prevComp.identity !== nextComp.identity) {
      const oldSet = this.store.fibersByComponent.get(prevComp.identity);
      oldSet?.delete(this);
      if (oldSet && oldSet.size === 0) this.store.fibersByComponent.delete(prevComp.identity);
      let newSet = this.store.fibersByComponent.get(nextComp.identity);
      if (!newSet) {
        newSet = new Set();
        this.store.fibersByComponent.set(nextComp.identity, newSet);
      }
      newSet.add(this);
    }
    this.component = nextComp;
    this.record.inject = injectScoped;
    this.record.provides = providesScoped;
    this.record.failed = false;
    this.failureReason = undefined;
    this.configValidated = false;
    // Supersede any in-flight/queued config updates from the previous component version
    for (const upd of this.pendingUpdates.splice(0)) {
      upd.status = "rejected";
      upd.reject(
        new CordisError("UPDATE_SUPERSEDED", `Configuration update superseded by replacement with "${nextComp.name}"`),
      );
    }
    this.epoch++;
    this._triggerUnloadOrReload();
    await this.settle();
  }

  /** @internal */
  _refresh(): void {
    if (this.id === 0) return;

    // 1. Inactive -> Loading (`L-Begin`)
    if (this.record.phase === "inactive") {
      if (this.inertia) return;
      if (this._canBeginLoadWithChecks()) {
        this._beginLoading();
      } else if (this.record.retired) {
        this._setPhase("disposed");
        this.store.garbageCollectRetired();
      }
      return;
    }

    // 2. Failed -> Disposed on retire
    if (this.record.phase === "failed") {
      if (this.record.retired && !this.inertia) {
        this._setPhase("disposed");
        this.store.garbageCollectRetired();
      }
      return;
    }

    // 3. Loading -> signal diversion (`L-Divert`); `_load()` will chain to `_unload()`
    if (this.record.phase === "loading") {
      if (!this._canContinueLoadWithChecks()) {
        this.controller?.abort();
      }
      return;
    }

    // 4. Active / Updating -> Unloading (`L-Leave`)
    if (isReadyPhase(this.record.phase)) {
      if (!this._canStayActiveWithChecks()) {
        if (this.record.phase === "active" && !this.inertia) {
          this._beginUnloading();
        } else {
          // Currently in `updating` inertia: abort signal and let `_runUpdate` chain into unload
          this.controller?.abort();
        }
      }
    }
  }

  private _triggerUnloadOrReload(): void {
    if (this.record.phase === "active" && !this.inertia) {
      this._beginUnloading();
    } else if (this.record.phase === "inactive" || this.record.phase === "failed") {
      if (!this.inertia) {
        this._setPhase("inactive");
        this._refresh();
      }
    } else {
      this.controller?.abort();
    }
  }

  private _setPhase(next: FiberPhase): void {
    const prev = this.record.phase;
    if (prev === next) return;
    const wasReady = isReadyPhase(prev);
    this.record.phase = next;
    try {
      this.store.events.emit("status", this, prev, next);
    } catch (err) {
      this.store.reportError(this, err);
    }
    const nowReady = isReadyPhase(next);
    if (wasReady !== nowReady) {
      this._notifyProvidedServices();
    }
  }

  private _notifyProvidedServices(): void {
    const slots = [...this.providedSlots];
    for (const slot of slots) {
      const entry = this.store.bindingEntries.get(slot);
      if (entry && entry.record.providerId === this.id) {
        this.store.notifyScopedKey(entry.record.key, entry.record.realm);
      }
    }
  }

  private _resolveReadyBinding(key: string, realm: number): BindingEntry<S> | undefined {
    const entry = this.store.getBindingEntry(key, realm);
    if (!entry || entry.withdrawn) return undefined;
    const provider = this.store.fiberMap.get(entry.record.providerId);
    if (!provider || !isReadyPhase(provider.state)) return undefined;
    if (entry.check) {
      try {
        if (!entry.check(this.ctx)) return undefined;
      } catch (err) {
        this.store.reportError(provider, err);
        return undefined;
      }
    }
    return entry;
  }

  private _canBeginLoadWithChecks(): boolean {
    if (!canBeginLoad(this.store.fibers, this.store.bindings, this.record)) return false;
    return this.record.inject.every((sk) => this._resolveReadyBinding(sk.key, sk.realm) !== undefined);
  }

  private _canContinueLoadWithChecks(): boolean {
    if (!canFinishLoad(this.store.fibers, this.store.bindings, this.record)) return false;
    return this.record.inject.every((sk) => {
      const entry = this._resolveReadyBinding(sk.key, sk.realm);
      if (!entry) return false;
      return this.record.committed.some(
        (v) => v.key === sk.key && v.realm === sk.realm && v.providerId === entry.record.providerId,
      );
    });
  }

  private _canStayActiveWithChecks(): boolean {
    if (canLeaveActive(this.store.fibers, this.store.bindings, this.record)) return false;
    return this.record.inject.every((sk) => {
      const entry = this._resolveReadyBinding(sk.key, sk.realm);
      if (!entry) return false;
      return this.record.committed.some(
        (v) => v.key === sk.key && v.realm === sk.realm && v.providerId === entry.record.providerId,
      );
    });
  }

  private _snapshotCommittedView(): Record<string, unknown> {
    const view: ViewEntry[] = [];
    this.committedValues.clear();
    const depsObj: Record<string, unknown> = Object.create(null);

    for (const sk of this.record.inject) {
      const entry = this._resolveReadyBinding(sk.key, sk.realm)!;
      view.push({ key: sk.key, realm: sk.realm, providerId: entry.record.providerId });
      this.committedValues.set(bindingSlotKey(sk.key, sk.realm), entry.value);
      depsObj[sk.key] = entry.value;
    }

    this.record.committed = view;
    return Object.freeze(depsObj);
  }

  private _beginLoading(): void {
    const deps = this._snapshotCommittedView();
    const loadEpoch = this.epoch;
    this.controller = undefined;
    this._setPhase("loading");
    this.inertia = this._runLoad(loadEpoch, deps);
  }

  private async _runLoad(loadEpoch: number, deps: Record<string, unknown>): Promise<void> {
    try {
      // Microtask yield: guarantees synchronous `ctx.use()` callers receive the handle cleanly
      // and matches Paper §4.4 inertia + #421 discipline.
      await Promise.resolve();

      if (this.epoch === loadEpoch && this._canContinueLoadWithChecks() && this.component) {
        // Validate config if needed (guard against stale validation after epoch bump / replace!)
        if (!this.configValidated) {
          const validated = this.component.validate
            ? await this.component.validate(this.rawConfig)
            : this.rawConfig;
          if (this.epoch === loadEpoch) {
            this.validatedConfig = validated;
            this.configValidated = true;
          }
        }

        if (this.epoch === loadEpoch && this._canContinueLoadWithChecks()) {
          const comp = this.component;
          let capturedInstance: T | undefined;
          const effectDispose = this._registerEffect(
            () => {
              const out = comp.run(this.ctx, deps, this.validatedConfig);
              if (out && typeof out === "object" && "value" in out && !("then" in out) && !(Symbol.iterator in out) && !(Symbol.asyncIterator in out)) {
                capturedInstance = out.value as T;
                return out.dispose;
              }
              if (out && typeof out === "object" && typeof (out as PromiseLike<any>).then === "function") {
                return Promise.resolve(out).then((resolved: any) => {
                  if (resolved && typeof resolved === "object" && "value" in resolved) {
                    capturedInstance = resolved.value as T;
                    return resolved.dispose;
                  }
                  return resolved;
                });
              }
              return out;
            },
            `apply(${comp.name})`,
            () => this.epoch === loadEpoch && this._canContinueLoadWithChecks(),
          );
          await effectDispose.ready;
          this.instanceValue = capturedInstance;
        }
      }
    } catch (err) {
      this.store.reportError(this, err);
      if (this.epoch === loadEpoch) {
        this.record.failed = true;
        this.failureReason = err;
      }
    }

    // Paper Thm 71 Dichotomy: either L-Finish -> ACTIVE, or L-Divert -> UNLOADING
    if (this.epoch === loadEpoch && this._canContinueLoadWithChecks()) {
      // Clear inertia BEFORE publishing `active` so a synchronous `dispose()` inside a
      // `"status"` / `"service"` activation callback can immediately enter `_beginUnloading()`.
      this.inertia = undefined;
      this._setPhase("active");
      if (this.record.phase === "active" && !this.inertia) {
        if (this.epoch !== loadEpoch || !this._canStayActiveWithChecks()) {
          this._beginUnloading();
        } else {
          this._maybeStartPendingUpdate();
        }
      }
    } else {
      // L-Divert -> UNLOADING (also handles failure rollback per Paper §4.4)
      if (!canDivertLoad(this.store.fibers, this.store.bindings, this.record) && this.epoch === loadEpoch && !this.record.failed) {
        // Check predicate failed (e.g., `[Service.check]` turned false)
      }
      this._setPhase("unloading");
      await this._runUnload();
    }
  }

  private _beginUnloading(): void {
    this._setPhase("unloading");
    this.inertia = this._runUnload();
  }

  private async _runUnload(): Promise<void> {
    this.instanceValue = undefined;

    // #421 Barrier: yield one microtask so any effect setup that synchronously triggered
    // this unload registers its disposer before we snapshot `managedEffects`.
    await Promise.resolve();

    const ctrl = this.controller;
    this.controller = undefined;
    ctrl?.abort();

    // 1. Paper Def 54 Guard (`!isReliedUpon`) + RCU Task Pinning (`activeTasks === 0`)
    while (!canBeginDrainEffects(this.store.fibers, this.record)) {
      await new Promise<void>((resolve) => {
        const wake = () => {
          if (canBeginDrainEffects(this.store.fibers, this.record)) {
            this.internalWaiters.delete(wake);
            resolve();
          }
        };
        this.internalWaiters.add(wake);
      });
    }

    // 2. Drain all fiber effects in LIFO order (Paper Thm 16), sharing in-flight teardowns (#353)
    while (this.managedEffects.size > 0 || !canCompleteUnload(this.store.fibers, this.store.effects, this.record)) {
      const batch = [...this.managedEffects].reverse();
      if (batch.length > 0) {
        for (const eff of batch) {
          this.managedEffects.delete(eff);
          try {
            await eff.dispose();
          } catch (err) {
            this.store.reportError(this, err);
          }
        }
      } else {
        // Wait for any detached/rolling-back effect record belonging to this fiber (#353 & #421)
        await new Promise<void>((resolve) => {
          const wake = () => {
            if (this.managedEffects.size > 0 || canCompleteUnload(this.store.fibers, this.store.effects, this.record)) {
              this.internalWaiters.delete(wake);
              resolve();
            }
          };
          this.internalWaiters.add(wake);
        });
      }
    }

    // 3. Clear committed view `omega` ONLY AFTER all effects & teardown finished (Paper Thm 70!)
    this.record.committed = [];
    this.committedValues.clear();
    this.store.wakeReliedWaiters();

    // 4. Transition out of `unloading` (inertial chaining per Paper Alg 5!)
    if (this.record.retired) {
      this._setPhase("disposed");
      this.inertia = undefined;
      this.store.garbageCollectRetired();
    } else if (this.record.failed) {
      this._setPhase("failed");
      this.inertia = undefined;
    } else {
      this._setPhase("inactive");
      this.inertia = undefined;
      // Chain back into reload if dependencies are now satisfied (Paper Alg 5 Line 33!)
      if (this._canBeginLoadWithChecks()) {
        this._beginLoading();
      }
    }
  }

  private async _validatePendingUpdate(upd: PendingUpdate): Promise<void> {
    try {
      const value = this.component?.validate
        ? await this.component.validate(upd.raw)
        : upd.raw;
      // Drop updates superseded by component replacement or disposal while validating
      if (!this.pendingUpdates.includes(upd)) return;
      if (this.isDisposed) {
        this._removePendingUpdate(upd);
        upd.reject(new CordisError("DISPOSED", `Fiber "${this.name}" disposed during update validation`));
        return;
      }
      upd.status = "fulfilled";
      upd.value = value;
      this._maybeStartPendingUpdate();
    } catch (err) {
      if (!this.pendingUpdates.includes(upd)) return;
      this._removePendingUpdate(upd);
      upd.status = "rejected";
      upd.reject(err);
      this._maybeStartPendingUpdate();
    }
  }

  private _removePendingUpdate(upd: PendingUpdate): void {
    const idx = this.pendingUpdates.indexOf(upd);
    if (idx >= 0) this.pendingUpdates.splice(idx, 1);
  }

  private _maybeStartPendingUpdate(): void {
    if (this.inertia || this.isDisposed) return;
    const latest = this.pendingUpdates[this.pendingUpdates.length - 1];
    if (!latest || latest.status !== "fulfilled") return;

    // Latest-wins: reject all earlier superseded updates
    const earlier = this.pendingUpdates.splice(0, this.pendingUpdates.length - 1);
    for (const old of earlier) {
      old.reject(new CordisError("UPDATE_SUPERSEDED", "Configuration update superseded by a newer update"));
    }
    const winner = this.pendingUpdates.pop()!;
    this.rawConfig = winner.raw;
    this.validatedConfig = winner.value;
    this.configValidated = true;
    winner.resolve();

    if (this.record.phase === "active") {
      this.inertia = this._runUpdate(winner.value);
    } else if (this.record.phase === "failed") {
      this.record.failed = false;
      this.failureReason = undefined;
      this._setPhase("inactive");
      this._refresh();
    }
  }

  private async _runUpdate(validatedCfg: unknown): Promise<void> {
    const updEpoch = this.epoch;
    this._setPhase("updating");
    let restartRequested = false;

    try {
      await this.updateEvents.cascade("update", validatedCfg, () => {
        restartRequested = true;
      });
    } catch (err) {
      this.store.reportError(this, err);
      if (this.epoch === updEpoch) {
        this.record.failed = true;
        this.failureReason = err;
      }
    }

    if (
      restartRequested ||
      this.epoch !== updEpoch ||
      this.record.failed ||
      !this._canStayActiveWithChecks()
    ) {
      this._setPhase("unloading");
      await this._runUnload();
    } else {
      this.inertia = undefined;
      this._setPhase("active");
      if (this.record.phase === "active" && !this.inertia) {
        if (this.epoch !== updEpoch || !this._canStayActiveWithChecks()) {
          this._beginUnloading();
        } else {
          this._maybeStartPendingUpdate();
        }
      }
    }
  }
}

// =========================================================================
// Context (Unified Effect + Coeffect Context Γ∞, Paper Def 24-28)
// =========================================================================

export class Context<S extends ServiceMap = ServiceMap> implements EventSubscriberContext {
  readonly fiber: Fiber<S, any>;
  private readonly store: RuntimeStore<S>;
  /** Immutable realm table `rho : K -> R` (Paper Def 24). */
  private readonly realms: ReadonlyMap<string, number>;
  /** Immutable interception metadata table `iota : K -> M_k[]` (Paper Def 26-27). */
  private readonly intercepts: ReadonlyMap<string, readonly unknown[]>;

  constructor(
    store?: RuntimeStore<S>,
    fiber?: Fiber<S, any>,
    realms?: ReadonlyMap<string, number>,
    intercepts?: ReadonlyMap<string, readonly unknown[]>,
  ) {
    if (store && fiber && realms && intercepts) {
      this.store = store;
      this.fiber = fiber;
      this.realms = realms;
      this.intercepts = intercepts;
    } else {
      const created = new RuntimeStore<S>();
      this.store = created;
      this.fiber = created.rootCtx.fiber;
      this.realms = created.rootCtx.realms;
      this.intercepts = created.rootCtx.intercepts;
    }
  }

  /** Lifecycle & service events emitted by the registry (`fiber`, `status`, `service`, `error`). */
  get events(): EventEmitter<RegistryEvents<S>> {
    return this.store.events;
  }

  /** Return the root context of this tree. */
  get root(): Context<S> {
    return this.store.rootCtx;
  }

  /** @internal */
  _deriveForFiber(fiber: Fiber<S, any>): Context<S> {
    return new Context<S>(this.store, fiber, this.realms, this.intercepts);
  }

  /** Current numeric isolation realm ID `rho(key)` for `key` (0 = default root realm). */
  realmOf(key: string): number {
    return this.realms.get(key) ?? 0;
  }

  /** Report an asynchronous/unhandled error through the registry error channel. */
  reportError(error: unknown): void {
    this.store.reportError(this.fiber, error);
  }

  // --- Derived Context Operations (Paper Def 23-27: immutable, zero mutation!) ---

  /**
   * Create a derived child context isolating service `key` into a fresh (or shared `realm` symbol)
   * isolation realm (`isolate(k, r)`, Paper Def 25). Leaves parent context completely unchanged.
   */
  isolate<K extends keyof S & string>(key: K, realm?: symbol): Context<S> {
    const nextRealms = new Map(this.realms);
    nextRealms.set(key, this.store.allocateRealmId(realm));
    return new Context<S>(this.store, this.fiber, nextRealms, this.intercepts);
  }

  /**
   * Create a derived child context attaching right-biased interception metadata `metadata`
   * for service `key` (`intercept(k, nu)`, Paper Def 27). Does not trigger reloads.
   */
  intercept<K extends keyof S & string>(key: K, metadata: unknown): Context<S> {
    const nextIntercepts = new Map(this.intercepts);
    const prev = this.intercepts.get(key) ?? [];
    nextIntercepts.set(key, [...prev, metadata]);
    return new Context<S>(this.store, this.fiber, this.realms, nextIntercepts);
  }

  /**
   * Resolve effective interception metadata for `key` using a right-biased monoid merge
   * `(M_k, oplus_k, eps_k)` (Paper Def 26-27: outer `intercept()` overrides inner declarations).
   */
  resolveIntercept<M = Record<string, unknown>>(
    key: keyof S & string,
    merge: (items: readonly M[]) => M = (items) => Object.assign({}, ...items) as M,
  ): M {
    const list = (this.intercepts.get(key) ?? []) as M[];
    return merge(list);
  }

  // --- Revertible Effects (Paper §3.1, Alg 1) ---

  /**
   * Register a revertible effect on the current fiber. Supports sync/async disposers and
   * sync/async generator effect iterators (Paper Def 8 & Def 17).
   */
  effect(setup: EffectSetup, label?: string): AsyncDisposable {
    return this.fiber._registerEffect(setup, label);
  }

  // --- Coeffect Provision & Checked Access (Paper §3.2, Alg 2 & Alg 6) ---

  /**
   * Provide service `value` at `key` in this context's isolation realm `rho(key)`.
   * Tracked as a revertible effect: unloading withdraws the binding only after all dependents drain.
   */
  provide<K extends keyof S & string>(
    key: K,
    value: S[K],
    options: ProvideOptions<S> = {},
  ): AsyncDisposable {
    const realm = this.realmOf(key);
    const slot = bindingSlotKey(key, realm);

    return this.effect(() => {
      // Reserve slot while an existing binding is active OR still withdrawing so a rebind
      // cannot overwrite a withdrawing entry and strand its dependent-drain waiter.
      if (
        this.store.bindingEntries.has(slot) ||
        !canProvideBinding(this.store.fibers, this.store.bindings, this.fiber.id, key, realm)
      ) {
        throw new CordisError(
          "DUPLICATE_PROVISION",
          `Service "${key}" is already provided or withdrawing in realm ${realm} (or fiber is not live)`,
        );
      }

      const bindingRec: BindingRecord = { key, realm, providerId: this.fiber.id };
      const entry: BindingEntry<S> = {
        record: bindingRec,
        value,
        check: options.check,
        releaseWaiters: new Set(),
        withdrawn: false,
      };
      this.store.bindings.push(bindingRec);
      this.store.bindingEntries.set(slot, entry);
      this.fiber._trackProvision(slot);

      if (this.fiber.isReady) {
        this.store.notifyScopedKey(key, realm);
      }

      return async () => {
        entry.withdrawn = true;
        const idx = this.store.bindings.indexOf(bindingRec);
        if (idx >= 0) this.store.bindings.splice(idx, 1);
        this.store.notifyScopedKey(key, realm);

        // Wait for every dependent whose committed view still names this binding to unload (Thm 70)
        const hasDependentOnThisSlot = () =>
          this.store.fibers.some(
            (f) =>
              f.id !== this.fiber.id &&
              isInstalledPhase(f.phase) &&
              f.committed.some((v) => v.key === key && v.realm === realm && v.providerId === this.fiber.id),
          );

        while (hasDependentOnThisSlot()) {
          await new Promise<void>((resolve) => {
            const wake = () => {
              if (!hasDependentOnThisSlot()) {
                entry.releaseWaiters.delete(wake);
                resolve();
              }
            };
            entry.releaseWaiters.add(wake);
          });
        }

        if (this.store.bindingEntries.get(slot) === entry) {
          this.store.bindingEntries.delete(slot);
        }
        this.fiber._untrackProvision(slot);
      };
    }, `provide(${key}@${realm})`);
  }

  /**
   * Checked coeffect access implementing Paper Algorithm 6 (`locateServiceWalk`) against
   * the fiber's frozen committed view `omega` and exact isolation realm `rho(key)`.
   * Throws `CordisError("UNDECLARED_ACCESS" | "INACTIVE_ACCESS")` if unauthorized.
   */
  require<K extends keyof S & string>(key: K): S[K] {
    const realm = this.realmOf(key);
    const res = locateServiceWalk(
      this.store.fibers,
      this.store.bindings,
      this.fiber.id,
      key,
      realm,
      this.store.fibers.length + 1,
    );
    if (res.status === "undeclared") {
      throw new CordisError(
        "UNDECLARED_ACCESS",
        `Cannot access service "${key}" without declaring it in inject (fiber "${this.fiber.name}")`,
      );
    }
    if (res.status === "inactive") {
      throw new CordisError(
        "INACTIVE_ACCESS",
        `Cannot access required service "${key}" while fiber "${this.fiber.name}" is inactive`,
      );
    }

    // Read from the fiber's frozen committed view first (guarantees availability during teardown!),
    // falling back to the live binding entry (e.g., own provision or root access).
    let walk: Fiber<S, any> | null = this.fiber;
    while (walk) {
      const own = walk._getCommittedValue(key, realm);
      if (own.found) return own.value as S[K];
      walk = walk.parent?.fiber ?? null;
    }
    const entry = this.store.getBindingEntry(key, realm);
    if (entry && entry.record.providerId === res.providerId) {
      return entry.value as S[K];
    }
    throw new CordisError("INACTIVE_ACCESS", `Service "${key}" binding is no longer available`);
  }

  /**
   * Optional lookup returning the current ready provider's value in `rho(key)` without
   * requiring `inject` (returns `undefined` if unavailable).
   */
  get<K extends keyof S & string>(key: K): S[K] | undefined {
    const realm = this.realmOf(key);
    const entry = this.store.getBindingEntry(key, realm);
    if (!entry || entry.withdrawn) return undefined;
    const provider = this.store.fiberMap.get(entry.record.providerId);
    if (!provider) return undefined;
    if (!isReadyPhase(provider.state)) {
      // Allow self / ancestor access to own non-ready provision
      const loc = locateServiceWalk(
        this.store.fibers,
        this.store.bindings,
        this.fiber.id,
        key,
        realm,
        this.store.fibers.length + 1,
      );
      if (loc.status !== "ok" || loc.providerId !== entry.record.providerId) return undefined;
    }
    return entry.value as S[K];
  }

  // --- Component Instantiation, Replacement & Introspection (Paper §4.2, §6.5) ---

  /** Instantiate `component` as a child fiber (`O-Insert` + `O-Retire` tracked on parent). */
  use<
    Deps extends readonly (keyof S & string)[] = readonly [],
    Cfg = void,
    Inst = void,
  >(
    component: Component<S, Deps, Cfg, Inst>,
    ...args: undefined extends Cfg ? [config?: Cfg] : [config: Cfg]
  ): Fiber<S, Inst> {
    this.fiber.assertLive();
    const norm = this.store.forwardComponent(component);
    const injectScoped: ScopedKey[] = norm.inject.map((k) => ({ key: k, realm: this.realmOf(k) }));
    const providesScoped: ScopedKey[] = norm.provides.map((k) => ({ key: k, realm: this.realmOf(k) }));
    const newId = this.store.nextFiberId++;

    if (!canInsertFiber(this.store.fibers, newId, this.fiber.id, providesScoped)) {
      throw new CordisError(
        "DUPLICATE_PROVISION",
        `Cannot mount component "${norm.name}": declared provisions conflict with an existing fiber in the same realm`,
      );
    }

    const rec: FiberRecord = {
      id: newId,
      parentId: this.fiber.id,
      inject: injectScoped,
      provides: providesScoped,
      retired: false,
      failed: false,
      phase: "inactive",
      committed: [],
      activeTasks: 0,
    };
    this.store.fibers.push(rec);
    const child = new Fiber<S, Inst>(this.store, rec, this, norm, args[0]);
    this.store.fiberMap.set(newId, child);

    const disposeHandle = this.effect(() => {
      child._startInitialLifecycle();
      return () => child._retireAndDrain();
    }, `use(${norm.name})`);
    child._attachParentEffect(disposeHandle);

    return child;
  }

  /** Reactive shorthand: run `fn(ctx, deps)` whenever all `deps` are ready, reverting on loss. */
  inject<const Deps extends readonly (keyof S & string)[]>(
    deps: Deps,
    fn: (ctx: Context<S>, deps: Readonly<Pick<S, Deps[number]>>) => EffectReturn,
    name?: string,
  ): Fiber<S, void> {
    return this.use<Deps, void, void>({
      name: name ?? (fn.name || "inject"),
      inject: deps,
      apply: (c: Context<S>, resolvedDeps: Readonly<Pick<S, Deps[number]>>) => fn(c, resolvedDeps),
    });
  }

  /**
   * Staged transactional replacement of `oldComponent` with `newComponent`:
   *   1. Evaluates optional `options.gate` BEFORE touching any running fiber.
   *   2. Swaps live fibers to `newComponent` and awaits settlement.
   *   3. If `rollbackOnFailure` (default `true`) and any swapped fiber fails to load,
   *      automatically rolls back to `oldComponent`.
   */
  async replace(
    oldComponent: Component<S, any, any, any>,
    newComponent: Component<S, any, any, any>,
    options: ReplaceOptions<S> = {},
  ): Promise<ReplaceResult> {
    const rollbackOnFailure = options.rollbackOnFailure ?? true;
    const oldNorm = this.store.forwardComponent(oldComponent);
    const newNorm = normalizeComponent(newComponent);

    if (options.gate) {
      const verdict = await options.gate(newComponent);
      if (!verdict.ok) {
        return { ok: false, stage: "rejected_gate", replaced: 0, reason: verdict.reason };
      }
    }

    const activeFibers = [...(this.store.fibersByComponent.get(oldNorm.identity) ?? [])];
    if (activeFibers.length === 0) {
      if (oldNorm.identity !== newNorm.identity) {
        this.store.componentAliases.set(oldNorm.identity, newNorm);
      }
      return { ok: true, stage: "noop", replaced: 0 };
    }

    const saved = activeFibers.map((f) => ({
      fiber: f,
      prevInject: [...f._getRecord().inject],
      prevProvides: [...f._getRecord().provides],
    }));

    for (const { fiber } of saved) {
      const parentCtx = fiber.parent ?? this.root;
      const nextInject: ScopedKey[] = newNorm.inject.map((k) => ({ key: k, realm: parentCtx.realmOf(k) }));
      const nextProvides: ScopedKey[] = newNorm.provides.map((k) => ({ key: k, realm: parentCtx.realmOf(k) }));
      await fiber._swapComponent(newNorm, nextInject, nextProvides);
    }

    const failed = saved.find(({ fiber }) => fiber.state === "failed");
    if (failed && rollbackOnFailure) {
      const snap = failed.fiber.snapshot;
      const reason =
        snap.state === "failed"
          ? snap.reason instanceof Error
            ? snap.reason.message
            : String(snap.reason)
          : "Replacement failed";
      for (const { fiber, prevInject, prevProvides } of saved) {
        await fiber._swapComponent(oldNorm, prevInject, prevProvides);
      }
      await this.store.quiesce();
      return { ok: false, stage: "rolled_back", replaced: 0, reason };
    }

    if (oldNorm.identity !== newNorm.identity) {
      this.store.componentAliases.set(oldNorm.identity, newNorm);
    }
    await this.store.quiesce();
    return { ok: true, stage: "committed", replaced: saved.length };
  }

  /** Detect any circular dependency cycle in the precedence graph `≺` (Paper Def 72 & §6.5). */
  checkCycles(): number[] | null {
    return this.store.findPrecedenceCycle();
  }

  /** Wait until all in-flight fiber transitions across this context tree settle (`quiet(γ)`). */
  quiesce(): Promise<void> {
    return this.store.quiesce();
  }

  /** Dispose the fiber associated with this context (or tear down the entire tree on root). */
  dispose(): Promise<void> {
    return this.fiber.dispose();
  }

  /** Read-only snapshot of the underlying verified kernel state (for inspection & MBT). */
  inspectKernel(): {
    fibers: readonly FiberRecord[];
    bindings: readonly BindingRecord[];
    effects: readonly EffectRecord[];
  } {
    return {
      fibers: this.store.fibers,
      bindings: this.store.bindings,
      effects: this.store.effects,
    };
  }
}
