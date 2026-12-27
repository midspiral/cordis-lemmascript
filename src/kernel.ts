/**
 * Verified Spatiotemporal Composability Kernel (`cordis-lemmascript`)
 *
 * Pure TypeScript control-plane kernel built directly from the formal calculus of:
 *   Yifan Shi, Wei Zhang, Tianyi Cui — "A Programming Paradigm for Spatiotemporal Composability"
 *   (arXiv:2608.25512)
 *
 * Every predicate and transition guard in this file is:
 *   1. Executed directly at runtime by `Context`, `Fiber`, `EffectTracker`, and `EventEmitter`.
 *   2. Translated to Dafny and proved unboundedly (0 assumes, 0 axioms) via LemmaScript (`lsc gen-check`).
 *   3. Lowered to Quint contracts (`src/kernel.contracts.qnt`) for exhaustive TLC model checking
 *      and live model-based testing (`runQuintMBT`).
 *
 * Paper-to-code map:
 *   - ScopedKey `(key, realm)`    -> K x R isolation realms (Def 24-25, §4.4)
 *   - ViewEntry                   -> committed view `omega : d -> N` (Def 49)
 *   - FiberRecord                 -> `<d, p, pi, tau, theta, omega>` + async inertia & tasks (Def 49, §4.4)
 *   - BindingRecord               -> `sigma_m` bindings with frozen realm (Def 50; fixes Cordis locate bug)
 *   - EffectRecord                -> witnessed effect tracking + shared async teardown (#353, #421)
 *   - TaggedEntry / table ops     -> Def 8 revertible & Def 46 commutative tagged-table coeffect (p. 29)
 */

export type FiberPhase =
  | "inactive"
  | "loading"
  | "active"
  | "updating"
  | "unloading"
  | "failed"
  | "disposed";

export type EffectPhase = "setup" | "armed" | "tearing_down" | "disposed";

export interface ScopedKey {
  key: string;
  realm: number;
}

export interface ViewEntry {
  key: string;
  realm: number;
  providerId: number;
}

export interface FiberRecord {
  id: number;
  parentId: number;
  inject: ScopedKey[];
  provides: ScopedKey[];
  retired: boolean;
  failed: boolean;
  phase: FiberPhase;
  committed: ViewEntry[];
  activeTasks: number;
}

export interface BindingRecord {
  key: string;
  realm: number;
  providerId: number;
}

export interface EffectRecord {
  id: number;
  fiberId: number;
  phase: EffectPhase;
  teardownFailed: boolean;
}

export type LocateStatus = "ok" | "inactive" | "undeclared";

export interface LocateResult {
  status: LocateStatus;
  providerId: number;
}

export interface TaggedEntry {
  tag: number;
  value: number;
}

// =========================================================================
// 1. Fiber Lifecycle Phase Predicates (Paper Def 49 & §4.4)
// =========================================================================

/** Accepts new effects and tasks (`LOADING | ACTIVE | UPDATING`). */
export function isLivePhase(phase: FiberPhase): boolean {
  //@ verify
  //@ ensures \result === (phase === "loading" || phase === "active" || phase === "updating")
  return phase === "loading" || phase === "active" || phase === "updating";
}

/** Publishes provided services into `sigma_gamma` (`ACTIVE | UPDATING`, Eq. 46). */
export function isReadyPhase(phase: FiberPhase): boolean {
  //@ verify
  //@ ensures \result === (phase === "active" || phase === "updating")
  return phase === "active" || phase === "updating";
}

/** Holds an accumulator and committed view `omega` (`LOADING | ACTIVE | UPDATING | UNLOADING`, Def 49). */
export function isInstalledPhase(phase: FiberPhase): boolean {
  //@ verify
  //@ ensures \result === (phase === "loading" || phase === "active" || phase === "updating" || phase === "unloading")
  return (
    phase === "loading" ||
    phase === "active" ||
    phase === "updating" ||
    phase === "unloading"
  );
}

/** Occupies an asynchronous inertial transition (`LOADING | UPDATING | UNLOADING`, §4.4). */
export function isInertialPhase(phase: FiberPhase): boolean {
  //@ verify
  //@ ensures \result === (phase === "loading" || phase === "updating" || phase === "unloading")
  return phase === "loading" || phase === "updating" || phase === "unloading";
}

// =========================================================================
// 2. Scoped Keys (K x R), Registry & Binding Lookups (Def 24-25, 50, §4.4)
// =========================================================================

export function sameScopedKey(a: ScopedKey, b: ScopedKey): boolean {
  //@ verify
  //@ ensures \result === (a.key === b.key && a.realm === b.realm)
  return a.key === b.key && a.realm === b.realm;
}

export function hasScopedKey(sks: ScopedKey[], key: string, realm: number): boolean {
  //@ verify
  //@ decreases sks.length
  if (sks.length === 0) return false;
  const h = sks[0];
  if (h.key === key && h.realm === realm) return true;
  return hasScopedKey(sks.slice(1), key, realm);
}

export function scopedKeysDisjoint(a: ScopedKey[], b: ScopedKey[]): boolean {
  //@ verify
  //@ decreases a.length
  if (a.length === 0) return true;
  const h = a[0];
  if (hasScopedKey(b, h.key, h.realm)) return false;
  return scopedKeysDisjoint(a.slice(1), b);
}

export function countScopedKey(sks: ScopedKey[], key: string, realm: number): number {
  //@ verify
  //@ decreases sks.length
  //@ ensures \result >= 0
  if (sks.length === 0) return 0;
  return (sks[0].key === key && sks[0].realm === realm ? 1 : 0) + countScopedKey(sks.slice(1), key, realm);
}

export function allScopedKeysOnce(remaining: ScopedKey[], all: ScopedKey[]): boolean {
  //@ verify
  //@ decreases remaining.length
  if (remaining.length === 0) return true;
  const h = remaining[0];
  if (countScopedKey(all, h.key, h.realm) !== 1) return false;
  return allScopedKeysOnce(remaining.slice(1), all);
}

export function scopedKeysUnique(sks: ScopedKey[]): boolean {
  //@ verify
  //@ ensures \result === allScopedKeysOnce(sks, sks)
  return allScopedKeysOnce(sks, sks);
}

export function hasFiber(fibers: FiberRecord[], id: number): boolean {
  //@ verify
  //@ decreases fibers.length
  if (fibers.length === 0) return false;
  const h = fibers[0];
  if (h.id === id) return true;
  return hasFiber(fibers.slice(1), id);
}

export function hasChildFiber(fibers: FiberRecord[], parentId: number): boolean {
  //@ verify
  //@ decreases fibers.length
  if (fibers.length === 0) return false;
  const h = fibers[0];
  if (h.parentId === parentId) return true;
  return hasChildFiber(fibers.slice(1), parentId);
}

export function isFiberReadyById(fibers: FiberRecord[], id: number): boolean {
  //@ verify
  //@ decreases fibers.length
  if (fibers.length === 0) return false;
  const h = fibers[0];
  if (h.id === id && isReadyPhase(h.phase)) return true;
  return isFiberReadyById(fibers.slice(1), id);
}

export function isFiberLiveById(fibers: FiberRecord[], id: number): boolean {
  //@ verify
  //@ decreases fibers.length
  if (fibers.length === 0) return false;
  const h = fibers[0];
  if (h.id === id && isLivePhase(h.phase)) return true;
  return isFiberLiveById(fibers.slice(1), id);
}

export function hasBinding(bindings: BindingRecord[], key: string, realm: number): boolean {
  //@ verify
  //@ decreases bindings.length
  if (bindings.length === 0) return false;
  const h = bindings[0];
  if (h.key === key && h.realm === realm) return true;
  return hasBinding(bindings.slice(1), key, realm);
}

export function hasBindingOwnedBy(
  bindings: BindingRecord[],
  providerId: number,
  key: string,
  realm: number,
): boolean {
  //@ verify
  //@ decreases bindings.length
  if (bindings.length === 0) return false;
  const h = bindings[0];
  if (h.providerId === providerId && h.key === key && h.realm === realm) return true;
  return hasBindingOwnedBy(bindings.slice(1), providerId, key, realm);
}

export function hasAnyBindingForFiber(bindings: BindingRecord[], providerId: number): boolean {
  //@ verify
  //@ decreases bindings.length
  if (bindings.length === 0) return false;
  const h = bindings[0];
  if (h.providerId === providerId) return true;
  return hasAnyBindingForFiber(bindings.slice(1), providerId);
}

/** True iff `(key, realm)` has an active/updating provider in `sigma_gamma` (Eq. 46). */
export function hasReadyProvider(
  bindings: BindingRecord[],
  fibers: FiberRecord[],
  key: string,
  realm: number,
): boolean {
  //@ verify
  //@ decreases bindings.length
  if (bindings.length === 0) return false;
  const h = bindings[0];
  if (h.key === key && h.realm === realm && isFiberReadyById(fibers, h.providerId)) return true;
  return hasReadyProvider(bindings.slice(1), fibers, key, realm);
}

/** Provider of `(key, realm)` in `sigma_gamma` (Eq. 46): only ACTIVE/UPDATING fibers publish bindings. */
export function findReadyProvider(
  bindings: BindingRecord[],
  fibers: FiberRecord[],
  key: string,
  realm: number,
): number {
  //@ verify
  //@ decreases bindings.length
  if (bindings.length === 0) return -1;
  const h = bindings[0];
  if (h.key === key && h.realm === realm) {
    return isFiberReadyById(fibers, h.providerId) ? h.providerId : -1;
  }
  return findReadyProvider(bindings.slice(1), fibers, key, realm);
}

/** `gamma |= d` (Eq. 22): every declared scoped dependency has an active/updating provider. */
export function allDepsSatisfied(
  deps: ScopedKey[],
  fibers: FiberRecord[],
  bindings: BindingRecord[],
): boolean {
  //@ verify
  //@ decreases deps.length
  if (deps.length === 0) return true;
  const h = deps[0];
  if (!hasReadyProvider(bindings, fibers, h.key, h.realm)) return false;
  return allDepsSatisfied(deps.slice(1), fibers, bindings);
}

export function lookupCommitted(view: ViewEntry[], key: string, realm: number): number {
  //@ verify
  //@ decreases view.length
  if (view.length === 0) return -1;
  const h = view[0];
  if (h.key === key && h.realm === realm) return h.providerId;
  return lookupCommitted(view.slice(1), key, realm);
}

export function hasCommittedReadyMatch(
  committed: ViewEntry[],
  fibers: FiberRecord[],
  bindings: BindingRecord[],
  key: string,
  realm: number,
): boolean {
  //@ verify
  //@ decreases committed.length
  if (committed.length === 0) return false;
  const h = committed[0];
  if (
    h.key === key &&
    h.realm === realm &&
    hasBindingOwnedBy(bindings, h.providerId, key, realm) &&
    isFiberReadyById(fibers, h.providerId)
  ) {
    return true;
  }
  return hasCommittedReadyMatch(committed.slice(1), fibers, bindings, key, realm);
}

/** True iff every declared dependency in `deps` resolves to the exact same ready provider in `committed` and `sigma_gamma`. */
export function committedMatchesTarget(
  deps: ScopedKey[],
  fibers: FiberRecord[],
  bindings: BindingRecord[],
  committed: ViewEntry[],
): boolean {
  //@ verify
  //@ decreases deps.length
  if (deps.length === 0) return true;
  const h = deps[0];
  if (!hasCommittedReadyMatch(committed, fibers, bindings, h.key, h.realm)) return false;
  return committedMatchesTarget(deps.slice(1), fibers, bindings, committed);
}

export function viewNamesProvider(view: ViewEntry[], providerId: number): boolean {
  //@ verify
  //@ decreases view.length
  if (view.length === 0) return false;
  const h = view[0];
  if (h.providerId === providerId) return true;
  return viewNamesProvider(view.slice(1), providerId);
}

/** `relied_n(gamma)` (Paper Def 54): some other installed fiber resolves a declared key to `providerId`. */
export function isReliedUpon(fibers: FiberRecord[], providerId: number): boolean {
  //@ verify
  //@ decreases fibers.length
  if (fibers.length === 0) return false;
  const h = fibers[0];
  if (h.id !== providerId && isInstalledPhase(h.phase) && viewNamesProvider(h.committed, providerId)) {
    return true;
  }
  return isReliedUpon(fibers.slice(1), providerId);
}

export function allProvisionsDisjoint(fibers: FiberRecord[], provides: ScopedKey[]): boolean {
  //@ verify
  //@ decreases fibers.length
  if (fibers.length === 0) return true;
  const h = fibers[0];
  if (!scopedKeysDisjoint(h.provides, provides)) return false;
  return allProvisionsDisjoint(fibers.slice(1), provides);
}

// =========================================================================
// 3. The 9-Rule Calculus Guards + Async Inertia & Tasks (Paper §4.2, §4.4)
// =========================================================================

/** `O-Insert`: fresh ID, valid parent, unique provisions disjoint from every existing fiber in each realm. */
export function canInsertFiber(
  fibers: FiberRecord[],
  newId: number,
  parentId: number,
  provides: ScopedKey[],
): boolean {
  //@ verify
  //@ ensures \result === (newId > 0 && !hasFiber(fibers, newId) && hasFiber(fibers, parentId) && scopedKeysUnique(provides) && allProvisionsDisjoint(fibers, provides))
  return (
    newId > 0 &&
    !hasFiber(fibers, newId) &&
    hasFiber(fibers, parentId) &&
    scopedKeysUnique(provides) &&
    allProvisionsDisjoint(fibers, provides)
  );
}

/** `O-Retire`: any non-root fiber present in the registry may be retired unconditionally. */
export function canRetireFiber(fibers: FiberRecord[], fiberId: number): boolean {
  //@ verify
  //@ ensures \result === (fiberId > 0 && hasFiber(fibers, fiberId))
  return fiberId > 0 && hasFiber(fibers, fiberId);
}

/** `O-Remove`: retired, inactive/failed/disposed, empty table (`sigma_n = empty`), and no children. */
export function canRemoveFiber(
  fibers: FiberRecord[],
  bindings: BindingRecord[],
  fiber: FiberRecord,
): boolean {
  //@ verify
  //@ ensures \result === (fiber.id > 0 && fiber.retired && !isInstalledPhase(fiber.phase) && !hasAnyBindingForFiber(bindings, fiber.id) && !hasChildFiber(fibers, fiber.id))
  return (
    fiber.id > 0 &&
    fiber.retired &&
    !isInstalledPhase(fiber.phase) &&
    !hasAnyBindingForFiber(bindings, fiber.id) &&
    !hasChildFiber(fibers, fiber.id)
  );
}

/** Provision admission (Def 20 / §4.4): live fiber and no conflicting binding in `(key, realm)`. */
export function canProvideBinding(
  fibers: FiberRecord[],
  bindings: BindingRecord[],
  fiberId: number,
  key: string,
  realm: number,
): boolean {
  //@ verify
  //@ ensures \result === (isFiberLiveById(fibers, fiberId) && !hasBinding(bindings, key, realm))
  return isFiberLiveById(fibers, fiberId) && !hasBinding(bindings, key, realm);
}

/** `L-Begin`: inactive, unretired, unfailed fiber whose dependencies are all satisfied. */
export function canBeginLoad(
  fibers: FiberRecord[],
  bindings: BindingRecord[],
  fiber: FiberRecord,
): boolean {
  //@ verify
  //@ ensures \result === (fiber.phase === "inactive" && !fiber.retired && !fiber.failed && allDepsSatisfied(fiber.inject, fibers, bindings))
  return (
    fiber.phase === "inactive" &&
    !fiber.retired &&
    !fiber.failed &&
    allDepsSatisfied(fiber.inject, fibers, bindings)
  );
}

/** `L-Iter` / `L-Finish`: loading fiber whose target view still matches its committed view `omega`. */
export function canFinishLoad(
  fibers: FiberRecord[],
  bindings: BindingRecord[],
  fiber: FiberRecord,
): boolean {
  //@ verify
  //@ ensures \result === (fiber.phase === "loading" && !fiber.retired && !fiber.failed && committedMatchesTarget(fiber.inject, fibers, bindings, fiber.committed))
  return (
    fiber.phase === "loading" &&
    !fiber.retired &&
    !fiber.failed &&
    committedMatchesTarget(fiber.inject, fibers, bindings, fiber.committed)
  );
}

/** `L-Divert`: loading fiber whose target view moved (retired, failed, or provider changed). */
export function canDivertLoad(
  fibers: FiberRecord[],
  bindings: BindingRecord[],
  fiber: FiberRecord,
): boolean {
  //@ verify
  //@ ensures \result === (fiber.phase === "loading" && (fiber.retired || fiber.failed || !committedMatchesTarget(fiber.inject, fibers, bindings, fiber.committed)))
  return (
    fiber.phase === "loading" &&
    (fiber.retired || fiber.failed || !committedMatchesTarget(fiber.inject, fibers, bindings, fiber.committed))
  );
}

/** `L-Leave`: active/updating fiber whose target view moved (stops providing BEFORE withdrawing!). */
export function canLeaveActive(
  fibers: FiberRecord[],
  bindings: BindingRecord[],
  fiber: FiberRecord,
): boolean {
  //@ verify
  //@ ensures \result === (isReadyPhase(fiber.phase) && (fiber.retired || fiber.failed || !committedMatchesTarget(fiber.inject, fibers, bindings, fiber.committed)))
  return (
    isReadyPhase(fiber.phase) &&
    (fiber.retired || fiber.failed || !committedMatchesTarget(fiber.inject, fibers, bindings, fiber.committed))
  );
}

/** Count effects owned by `fiberId` that are still setting up or tearing down (#353 & #421). */
export function countPendingEffects(effects: EffectRecord[], fiberId: number): number {
  //@ verify
  //@ decreases effects.length
  //@ ensures \result >= 0
  if (effects.length === 0) return 0;
  return (effects[0].fiberId === fiberId && effects[0].phase !== "disposed" ? 1 : 0) + countPendingEffects(effects.slice(1), fiberId);
}

/**
 * Guard on `L-Unload` phase 1 (begin draining effects):
 *   - fiber is `unloading`
 *   - `!isReliedUpon(fibers, fiber.id)` (Paper Def 54 guard: every dependent has already unloaded!)
 *   - `fiber.activeTasks === 0` (RCU task pinning: every in-flight task settled!)
 */
export function canBeginDrainEffects(fibers: FiberRecord[], fiber: FiberRecord): boolean {
  //@ verify
  //@ ensures \result === (fiber.phase === "unloading" && !isReliedUpon(fibers, fiber.id) && fiber.activeTasks === 0)
  return (
    fiber.phase === "unloading" &&
    !isReliedUpon(fibers, fiber.id) &&
    fiber.activeTasks === 0
  );
}

/**
 * Guard on `L-Unload` phase 2 (complete unload -> `inactive` / `failed` / `disposed`):
 *   - `canBeginDrainEffects` holds AND
 *   - every registered effect teardown for `fiber.id` has reached `"disposed"` (fixes Cordis #353 & #421!).
 */
export function canCompleteUnload(
  fibers: FiberRecord[],
  effects: EffectRecord[],
  fiber: FiberRecord,
): boolean {
  //@ verify
  //@ ensures \result === (canBeginDrainEffects(fibers, fiber) && countPendingEffects(effects, fiber.id) === 0)
  return canBeginDrainEffects(fibers, fiber) && countPendingEffects(effects, fiber.id) === 0;
}

// =========================================================================
// 4. Effect Tracking Guards (Paper Alg 1 + Fixes for #353, #421, Sync Throw)
// =========================================================================

export function canRegisterEffect(fiber: FiberRecord): boolean {
  //@ verify
  //@ ensures \result === (isLivePhase(fiber.phase) && !fiber.retired)
  return isLivePhase(fiber.phase) && !fiber.retired;
}

/** Only a `"setup"` or `"armed"` effect starts teardown; `"tearing_down"` shares the in-flight promise (#353). */
export function canStartEffectTeardown(eff: EffectRecord): boolean {
  //@ verify
  //@ ensures \result === (eff.phase === "setup" || eff.phase === "armed")
  return eff.phase === "setup" || eff.phase === "armed";
}

export function shouldWaitSharedTeardown(eff: EffectRecord): boolean {
  //@ verify
  //@ ensures \result === (eff.phase === "tearing_down")
  return eff.phase === "tearing_down";
}

export function canCompleteEffectTeardown(eff: EffectRecord): boolean {
  //@ verify
  //@ ensures \result === (eff.phase === "tearing_down")
  return eff.phase === "tearing_down";
}

// =========================================================================
// 5. Committed-View Context Access (`locateService`, Paper Algorithm 6)
// =========================================================================

export function findFiberIndex(fibers: FiberRecord[], id: number): number {
  //@ verify
  //@ decreases fibers.length
  //@ ensures \result >= -1 && \result < fibers.length
  if (fibers.length === 0) return -1;
  const h = fibers[0];
  if (h.id === id) return 0;
  const sub = findFiberIndex(fibers.slice(1), id);
  return sub < 0 ? -1 : sub + 1;
}

/**
 * Paper Algorithm 6 (`resolve` / `locate`), checking frozen `binding.realm === realm`
 * rather than mutated context prototype chains (eliminates Cordis Issue #1 by construction).
 */
export function locateServiceWalk(
  fibers: FiberRecord[],
  bindings: BindingRecord[],
  fiberId: number,
  key: string,
  realm: number,
  fuel: number,
): LocateResult {
  //@ verify
  //@ requires fuel >= 0
  //@ decreases fuel
  if (fuel === 0) return { status: "undeclared", providerId: -1 };
  const idx = findFiberIndex(fibers, fiberId);
  if (idx < 0 || idx >= fibers.length) return { status: "undeclared", providerId: -1 };
  const f = fibers[idx];

  // 1. Fiber itself provides `(key, realm)` in `bindings`
  if (hasBindingOwnedBy(bindings, f.id, key, realm)) {
    return { status: "ok", providerId: f.id };
  }

  // 2. Installed fiber holds `(key, realm)` in its committed view `omega`
  if (isInstalledPhase(f.phase)) {
    const p = lookupCommitted(f.committed, key, realm);
    if (p >= 0) return { status: "ok", providerId: p };
  }

  // 3. Inactive/failed fiber declares `(key, realm)` in `inject`
  if (!isInstalledPhase(f.phase) && hasScopedKey(f.inject, key, realm)) {
    return { status: "inactive", providerId: -1 };
  }

  // 4. Root context allows direct ready-provider lookup
  if (f.id === 0) {
    const rootP = findReadyProvider(bindings, fibers, key, realm);
    if (rootP >= 0) return { status: "ok", providerId: rootP };
    return { status: "undeclared", providerId: -1 };
  }

  // 5. Walk to parent fiber
  if (f.parentId < 0 || f.parentId === f.id) {
    return { status: "undeclared", providerId: -1 };
  }
  return locateServiceWalk(fibers, bindings, f.parentId, key, realm, fuel - 1);
}

// =========================================================================
// 6. Precedence Relation `n < m` (Paper Def 72 & §6.5 Cycle Detection)
// =========================================================================

/** `a < b` (Def 72): `a` declares a provision that `b` injects in the same realm. */
export function fiberPrecedes(a: FiberRecord, b: FiberRecord): boolean {
  //@ verify
  //@ ensures \result === (a.id !== b.id && !scopedKeysDisjoint(a.provides, b.inject))
  return a.id !== b.id && !scopedKeysDisjoint(a.provides, b.inject);
}

// =========================================================================
// 7. Verified Witnessed Coeffect: Tagged Entry Table (Paper §3.4.2, p. 29)
//    Demonstrates both Def 8 (Revertibility) and Def 46 (Commutativity).
// =========================================================================

export function tableHasTag(entries: TaggedEntry[], tag: number): boolean {
  //@ verify
  //@ decreases entries.length
  if (entries.length === 0) return false;
  const h = entries[0];
  if (h.tag === tag) return true;
  return tableHasTag(entries.slice(1), tag);
}

export function tableLookup(entries: TaggedEntry[], tag: number): number {
  //@ verify
  //@ decreases entries.length
  if (entries.length === 0) return -1;
  const h = entries[0];
  if (h.tag === tag) return h.value;
  return tableLookup(entries.slice(1), tag);
}

export function tableTagsUnique(entries: TaggedEntry[]): boolean {
  //@ verify
  //@ decreases entries.length
  if (entries.length === 0) return true;
  const h = entries[0];
  const rest = entries.slice(1);
  if (tableHasTag(rest, h.tag)) return false;
  return tableTagsUnique(rest);
}

/** Insert `(tag, value)` into a tagged table (precondition: `!tableHasTag(entries, tag)`). */
export function tableInsert(entries: TaggedEntry[], tag: number, value: number): TaggedEntry[] {
  //@ verify
  //@ requires !tableHasTag(entries, tag)
  //@ ensures \result.length === entries.length + 1
  return [...entries, { tag, value }];
}

/** Inverse of `tableInsert(entries, tag, value)`: removes the entry with `tag`. */
export function tableRemove(entries: TaggedEntry[], tag: number): TaggedEntry[] {
  //@ verify
  //@ decreases entries.length
  if (entries.length === 0) return [];
  const h = entries[0];
  const rest = tableRemove(entries.slice(1), tag);
  if (h.tag === tag) return rest;
  return [h, ...rest];
}
