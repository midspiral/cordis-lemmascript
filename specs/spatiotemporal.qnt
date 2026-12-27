// Contract-linked spatiotemporal transition model for `cordis-lemmascript`.
// Links directly to `src/kernel.contracts.qnt` generated from `src/kernel.ts` via `lemmascript-quint`.
//
// Models a 3-fiber dependency chain in Realm 0 (P1 -> M2 -> C3) plus an isolated provider
// in Realm 1 (P4), concurrent async effect teardowns (#353), setup-triggered unloads (#421),
// RCU-pinned tasks (`fiber.task()`), and dependent-before-provider unloading (Paper Thm 70).

module spatiotemporal_base {
  import kernel_contracts.* from "../src/kernel.contracts"

  // Fiber topology (fixed slots; inserted/retired dynamically):
  //   0: root (always active, parent -1)
  //   1: P1 — provides ("db", realm 0), injects []
  //   2: M2 — injects [("db", realm 0)], provides [("api", realm 0)]
  //   3: C3 — injects [("api", realm 0)], provides []
  //   4: P4 — provides [("db", realm 1)], injects [] (isolated realm!)

  pure val ROOT_REC: FiberRecord = {
    id: 0, parentId: -1, inject: [], provides: [],
    retired: false, failed: false, phase: "active", committed: [], activeTasks: 0,
  }

  pure def mkFiberSpec(fid: int): FiberRecord =
    if (fid == 1) {
      id: 1, parentId: 0, inject: [], provides: [{ key: "db", realm: 0 }],
      retired: false, failed: false, phase: "inactive", committed: [], activeTasks: 0,
    } else if (fid == 2) {
      id: 2, parentId: 0, inject: [{ key: "db", realm: 0 }], provides: [{ key: "api", realm: 0 }],
      retired: false, failed: false, phase: "inactive", committed: [], activeTasks: 0,
    } else if (fid == 3) {
      id: 3, parentId: 0, inject: [{ key: "api", realm: 0 }], provides: [],
      retired: false, failed: false, phase: "inactive", committed: [], activeTasks: 0,
    } else {
      id: 4, parentId: 0, inject: [], provides: [{ key: "db", realm: 1 }],
      retired: false, failed: false, phase: "inactive", committed: [], activeTasks: 0,
    }

  var fibers: List[FiberRecord]
  var bindings: List[BindingRecord]
  var effects: List[EffectRecord]
  var nextEffectId: int
  // Ghost oracle counters for safety invariants
  var providerUnloadedWhileRelied: int
  var unloadedWithPendingEffect: int
  var unloadedWithActiveTask: int
  var teardownStarts: int -> int
  var crossRealmBindCount: int

  pure def insertFiberSorted(fs: List[FiberRecord], rec: FiberRecord): List[FiberRecord] = {
    val st = fs.foldl({ inserted: false, list: [] }, (acc, f) =>
      if (not(acc.inserted) and rec.id < f.id)
        { inserted: true, list: acc.list.append(rec).append(f) }
      else
        { inserted: acc.inserted, list: acc.list.append(f) }
    )
    if (st.inserted) st.list else st.list.append(rec)
  }

  pure def insertBindingSorted(bs: List[BindingRecord], rec: BindingRecord): List[BindingRecord] = {
    val st = bs.foldl({ inserted: false, list: [] }, (acc, b) =>
      if (not(acc.inserted) and rec.providerId < b.providerId)
        { inserted: true, list: acc.list.append(rec).append(b) }
      else
        { inserted: acc.inserted, list: acc.list.append(b) }
    )
    if (st.inserted) st.list else st.list.append(rec)
  }

  pure def getFiber(fs: List[FiberRecord], fid: int): FiberRecord =
    fs.foldl(ROOT_REC, (acc, f) => if (f.id == fid) f else acc)

  pure def updateFiber(fs: List[FiberRecord], fid: int, nextF: FiberRecord): List[FiberRecord] =
    fs.foldl([], (acc, f) => acc.append(if (f.id == fid) nextF else f))

  pure def removeFiberById(fs: List[FiberRecord], fid: int): List[FiberRecord] =
    fs.foldl([], (acc, f) => if (f.id == fid) acc else acc.append(f))

  pure def removeBindingsOf(bs: List[BindingRecord], fid: int): List[BindingRecord] =
    bs.foldl([], (acc, b) => if (b.providerId == fid) acc else acc.append(b))

  pure def getEffect(es: List[EffectRecord], eid: int): EffectRecord =
    es.foldl({ id: -1, fiberId: -1, phase: "disposed", teardownFailed: false },
      (acc, e) => if (e.id == eid) e else acc)

  pure def updateEffect(es: List[EffectRecord], eid: int, nextE: EffectRecord): List[EffectRecord] =
    es.foldl([], (acc, e) => acc.append(if (e.id == eid) nextE else e))

  pure def resolveReadyProviderInRealm(fs: List[FiberRecord], bs: List[BindingRecord], k: str, r: int): int =
    bs.foldl(-1, (acc, b) =>
      if (b.key == k and b.realm == r and isFiberReadyById(fs, b.providerId)) b.providerId else acc
    )

  pure def buildCommittedView(fs: List[FiberRecord], bs: List[BindingRecord], deps: List[ScopedKey]): List[ViewEntry] =
    deps.foldl([], (acc, sk) =>
      acc.append({ key: sk.key, realm: sk.realm, providerId: resolveReadyProviderInRealm(fs, bs, sk.key, sk.realm) })
    )

  pure def hasActiveEffectFor(es: List[EffectRecord], fid: int): bool =
    es.foldl(false, (acc, e) => acc or (e.fiberId == fid and e.phase != "disposed"))

  pure def fiberIds(fs: List[FiberRecord]): Set[int] =
    fs.foldl(Set(), (acc, f) => acc.union(Set(f.id)))

  action init = all {
    fibers' = [ROOT_REC],
    bindings' = [],
    effects' = [],
    nextEffectId' = 1,
    providerUnloadedWhileRelied' = 0,
    unloadedWithPendingEffect' = 0,
    unloadedWithActiveTask' = 0,
    teardownStarts' = Map(),
    crossRealmBindCount' = 0,
  }

  // --- Orchestration Rules (Paper §4.2.1) ---

  action insertFiber(fid: int): bool = {
    val spec = mkFiberSpec(fid)
    all {
      canInsertFiber(fibers, fid, spec.parentId, spec.provides),
      fibers' = insertFiberSorted(fibers, spec),
      bindings' = bindings,
      effects' = effects,
      nextEffectId' = nextEffectId,
      providerUnloadedWhileRelied' = providerUnloadedWhileRelied,
      unloadedWithPendingEffect' = unloadedWithPendingEffect,
      unloadedWithActiveTask' = unloadedWithActiveTask,
      teardownStarts' = teardownStarts,
      crossRealmBindCount' = crossRealmBindCount,
    }
  }

  action retireFiber(fid: int): bool = {
    val f = getFiber(fibers, fid)
    all {
      canRetireFiber(fibers, fid),
      not(f.retired),
      fibers' = updateFiber(fibers, fid, { ...f, retired: true }),
      bindings' = bindings,
      effects' = effects,
      nextEffectId' = nextEffectId,
      providerUnloadedWhileRelied' = providerUnloadedWhileRelied,
      unloadedWithPendingEffect' = unloadedWithPendingEffect,
      unloadedWithActiveTask' = unloadedWithActiveTask,
      teardownStarts' = teardownStarts,
      crossRealmBindCount' = crossRealmBindCount,
    }
  }

  action removeFiber(fid: int): bool = {
    val f = getFiber(fibers, fid)
    all {
      hasFiber(fibers, fid),
      canRemoveFiber(fibers, bindings, f),
      fibers' = removeFiberById(fibers, fid),
      bindings' = bindings,
      effects' = effects,
      nextEffectId' = nextEffectId,
      providerUnloadedWhileRelied' = providerUnloadedWhileRelied,
      unloadedWithPendingEffect' = unloadedWithPendingEffect,
      unloadedWithActiveTask' = unloadedWithActiveTask,
      teardownStarts' = teardownStarts,
      crossRealmBindCount' = crossRealmBindCount,
    }
  }

  // --- Lifecycle Rules (Paper §4.2.2 + Inertial Async §4.4) ---

  action beginLoad(fid: int): bool = {
    val f = getFiber(fibers, fid)
    val view = buildCommittedView(fibers, bindings, f.inject)
    val wrongRealm = view.foldl(false, (acc, v) =>
      acc or not(hasBindingOwnedBy(bindings, v.providerId, v.key, v.realm))
    )
    all {
      fid > 0,
      hasFiber(fibers, fid),
      canBeginLoad(fibers, bindings, f),
      fibers' = updateFiber(fibers, fid, { ...f, phase: "loading", committed: view }),
      bindings' = bindings,
      effects' = effects,
      nextEffectId' = nextEffectId,
      providerUnloadedWhileRelied' = providerUnloadedWhileRelied,
      unloadedWithPendingEffect' = unloadedWithPendingEffect,
      unloadedWithActiveTask' = unloadedWithActiveTask,
      teardownStarts' = teardownStarts,
      crossRealmBindCount' = crossRealmBindCount + (if (wrongRealm) 1 else 0),
    }
  }

  // During `loading`, fiber may provide its declared service key (`ctx.provide`)
  action provideDuringLoad(fid: int): bool = {
    val f = getFiber(fibers, fid)
    all {
      fid > 0,
      hasFiber(fibers, fid),
      f.phase == "loading",
      f.provides.length() > 0,
      val sk = f.provides[0]
      all {
        canProvideBinding(fibers, bindings, fid, sk.key, sk.realm),
        bindings' = insertBindingSorted(bindings, { key: sk.key, realm: sk.realm, providerId: fid }),
      },
      fibers' = fibers,
      effects' = effects,
      nextEffectId' = nextEffectId,
      providerUnloadedWhileRelied' = providerUnloadedWhileRelied,
      unloadedWithPendingEffect' = unloadedWithPendingEffect,
      unloadedWithActiveTask' = unloadedWithActiveTask,
      teardownStarts' = teardownStarts,
      crossRealmBindCount' = crossRealmBindCount,
    }
  }

  // L-Finish: loading -> active (only when target still matches committed view)
  action finishLoad(fid: int): bool = {
    val f = getFiber(fibers, fid)
    // Total-on-provision discipline: a providing fiber publishes its binding before ACTIVE
    val provOk = if (f.provides.length() > 0)
      hasBindingOwnedBy(bindings, fid, f.provides[0].key, f.provides[0].realm)
    else true
    all {
      fid > 0,
      hasFiber(fibers, fid),
      provOk,
      canFinishLoad(fibers, bindings, f),
      fibers' = updateFiber(fibers, fid, { ...f, phase: "active" }),
      bindings' = bindings,
      effects' = effects,
      nextEffectId' = nextEffectId,
      providerUnloadedWhileRelied' = providerUnloadedWhileRelied,
      unloadedWithPendingEffect' = unloadedWithPendingEffect,
      unloadedWithActiveTask' = unloadedWithActiveTask,
      teardownStarts' = teardownStarts,
      crossRealmBindCount' = crossRealmBindCount,
    }
  }

  // L-Divert: loading -> unloading when target moved or retired
  action divertLoad(fid: int): bool = {
    val f = getFiber(fibers, fid)
    all {
      fid > 0,
      hasFiber(fibers, fid),
      canDivertLoad(fibers, bindings, f),
      fibers' = updateFiber(fibers, fid, { ...f, phase: "unloading" }),
      bindings' = bindings,
      effects' = effects,
      nextEffectId' = nextEffectId,
      providerUnloadedWhileRelied' = providerUnloadedWhileRelied,
      unloadedWithPendingEffect' = unloadedWithPendingEffect,
      unloadedWithActiveTask' = unloadedWithActiveTask,
      teardownStarts' = teardownStarts,
      crossRealmBindCount' = crossRealmBindCount,
    }
  }

  // L-Leave: active -> unloading when retired or provider left ready
  action leaveActive(fid: int): bool = {
    val f = getFiber(fibers, fid)
    all {
      fid > 0,
      hasFiber(fibers, fid),
      canLeaveActive(fibers, bindings, f),
      fibers' = updateFiber(fibers, fid, { ...f, phase: "unloading" }),
      bindings' = bindings,
      effects' = effects,
      nextEffectId' = nextEffectId,
      providerUnloadedWhileRelied' = providerUnloadedWhileRelied,
      unloadedWithPendingEffect' = unloadedWithPendingEffect,
      unloadedWithActiveTask' = unloadedWithActiveTask,
      teardownStarts' = teardownStarts,
      crossRealmBindCount' = crossRealmBindCount,
    }
  }

  // --- Effects & Tasks (Paper §3.1, #353, #421, RCU Pinning) ---

  action registerEffect(fid: int): bool = {
    val f = getFiber(fibers, fid)
    all {
      fid > 0,
      hasFiber(fibers, fid),
      canRegisterEffect(f),
      not(canLeaveActive(fibers, bindings, f)),
      not(canDivertLoad(fibers, bindings, f)),
      nextEffectId <= 1,
      effects' = effects.append({ id: nextEffectId, fiberId: fid, phase: "armed", teardownFailed: false }),
      nextEffectId' = nextEffectId + 1,
      fibers' = fibers,
      bindings' = bindings,
      providerUnloadedWhileRelied' = providerUnloadedWhileRelied,
      unloadedWithPendingEffect' = unloadedWithPendingEffect,
      unloadedWithActiveTask' = unloadedWithActiveTask,
      teardownStarts' = teardownStarts,
      crossRealmBindCount' = crossRealmBindCount,
    }
  }

  // Start effect teardown (either manual `dispose()` while live OR during fiber unload drain!)
  action startEffectTeardown(eid: int): bool = {
    val e = getEffect(effects, eid)
    val f = getFiber(fibers, e.fiberId)
    val allowedWhenUnloading = f.phase != "unloading" or canBeginDrainEffects(fibers, f)
    val prevStarts = if (teardownStarts.keys().contains(eid)) teardownStarts.get(eid) else 0
    all {
      e.id == eid,
      canStartEffectTeardown(e),
      allowedWhenUnloading,
      effects' = updateEffect(effects, eid, { ...e, phase: "tearing_down" }),
      fibers' = fibers,
      bindings' = bindings,
      nextEffectId' = nextEffectId,
      providerUnloadedWhileRelied' = providerUnloadedWhileRelied,
      unloadedWithPendingEffect' = unloadedWithPendingEffect,
      unloadedWithActiveTask' = unloadedWithActiveTask,
      teardownStarts' = teardownStarts.put(eid, prevStarts + 1),
      crossRealmBindCount' = crossRealmBindCount,
    }
  }

  action completeEffectTeardown(eid: int): bool = {
    val e = getEffect(effects, eid)
    all {
      e.id == eid,
      canCompleteEffectTeardown(e),
      effects' = updateEffect(effects, eid, { ...e, phase: "disposed" }),
      fibers' = fibers,
      bindings' = bindings,
      nextEffectId' = nextEffectId,
      providerUnloadedWhileRelied' = providerUnloadedWhileRelied,
      unloadedWithPendingEffect' = unloadedWithPendingEffect,
      unloadedWithActiveTask' = unloadedWithActiveTask,
      teardownStarts' = teardownStarts,
      crossRealmBindCount' = crossRealmBindCount,
    }
  }

  action startTask(fid: int): bool = {
    val f = getFiber(fibers, fid)
    all {
      fid > 0,
      hasFiber(fibers, fid),
      canRegisterEffect(f),
      not(canLeaveActive(fibers, bindings, f)),
      not(canDivertLoad(fibers, bindings, f)),
      f.activeTasks == 0,
      fibers' = updateFiber(fibers, fid, { ...f, activeTasks: f.activeTasks + 1 }),
      bindings' = bindings,
      effects' = effects,
      nextEffectId' = nextEffectId,
      providerUnloadedWhileRelied' = providerUnloadedWhileRelied,
      unloadedWithPendingEffect' = unloadedWithPendingEffect,
      unloadedWithActiveTask' = unloadedWithActiveTask,
      teardownStarts' = teardownStarts,
      crossRealmBindCount' = crossRealmBindCount,
    }
  }

  action finishTask(fid: int): bool = {
    val f = getFiber(fibers, fid)
    all {
      fid > 0,
      hasFiber(fibers, fid),
      f.activeTasks > 0,
      fibers' = updateFiber(fibers, fid, { ...f, activeTasks: f.activeTasks - 1 }),
      bindings' = bindings,
      effects' = effects,
      nextEffectId' = nextEffectId,
      providerUnloadedWhileRelied' = providerUnloadedWhileRelied,
      unloadedWithPendingEffect' = unloadedWithPendingEffect,
      unloadedWithActiveTask' = unloadedWithActiveTask,
      teardownStarts' = teardownStarts,
      crossRealmBindCount' = crossRealmBindCount,
    }
  }

  // L-Unload: guarded by `!isReliedUpon` (Thm 70), `activeTasks == 0`, AND `countPendingEffects == 0` (#353)!
  action completeUnload(fid: int): bool = {
    val f = getFiber(fibers, fid)
    val nextPhase = if (f.retired) "disposed" else "inactive"
    val relied = isReliedUpon(fibers, fid)
    val pendingEff = hasActiveEffectFor(effects, fid)
    val activeT = f.activeTasks > 0
    all {
      fid > 0,
      hasFiber(fibers, fid),
      canCompleteUnload(fibers, effects, f),
      fibers' = updateFiber(fibers, fid, { ...f, phase: nextPhase, committed: [] }),
      bindings' = removeBindingsOf(bindings, fid),
      effects' = effects,
      nextEffectId' = nextEffectId,
      providerUnloadedWhileRelied' = providerUnloadedWhileRelied + (if (relied) 1 else 0),
      unloadedWithPendingEffect' = unloadedWithPendingEffect + (if (pendingEff) 1 else 0),
      unloadedWithActiveTask' = unloadedWithActiveTask + (if (activeT) 1 else 0),
      teardownStarts' = teardownStarts,
      crossRealmBindCount' = crossRealmBindCount,
    }
  }

  // =========================================================================
  // 7 Global Safety Invariants (Checked Exhaustively in TLC!)
  // =========================================================================

  // 1. Paper Thm 64: every installed fiber's committed view names existing installed providers
  val WellFormedInv =
    fibers.foldl(true, (acc, f) =>
      acc and (if (isInstalledPhase(f.phase))
        f.committed.foldl(true, (vacc, v) =>
          vacc and hasFiber(fibers, v.providerId) and isInstalledPhase(getFiber(fibers, v.providerId).phase)
        )
      else f.committed.length() == 0)
    )

  // 2. Paper Thm 70: no provider ever unloads while any consumer still relies on it
  val DependentBeforeProviderInv =
    providerUnloadedWhileRelied == 0 and
    fibers.foldl(true, (acc, f) =>
      acc and (if (isInstalledPhase(f.phase))
        f.committed.foldl(true, (vacc, v) =>
          vacc and hasBindingOwnedBy(bindings, v.providerId, v.key, v.realm)
        )
      else true)
    )

  // 3. RCU Task Pinning: no fiber ever unloads while active tasks remain
  val NoPrematureTaskDrainInv = unloadedWithActiveTask == 0

  // 4. Fixes Cordis #353 & #421: no fiber completes unload with an un-disposed / tearing-down effect
  val NoPrematureEffectUnloadInv = unloadedWithPendingEffect == 0

  // 5. Single teardown execution: every effect starts teardown at most once (tested by bug_double_teardown.qnt)
  val SingleTeardownInv =
    teardownStarts.keys().forall(eid => teardownStarts.get(eid) <= 1)

  // 6. Paper Def 24-25 / Cordis Issue #1: isolation realms never cross-bind
  val RealmIsolationInv =
    crossRealmBindCount == 0 and
    fibers.foldl(true, (acc, f) =>
      acc and f.committed.foldl(true, (vacc, v) =>
        vacc and (if (f.id == 2) v.providerId != 4 else true)
      )
    )

  // 7. Single-source binding uniqueness per (key, realm)
  val UniqueBindingsInv =
    bindings.foldl(true, (acc, b) =>
      acc and (bindings.foldl(0, (c, b2) =>
        if (b2.key == b.key and b2.realm == b.realm) c + 1 else c
      ) == 1)
    )

  val Safety =
    WellFormedInv and
    DependentBeforeProviderInv and
    NoPrematureTaskDrainInv and
    NoPrematureEffectUnloadInv and
    SingleTeardownInv and
    RealmIsolationInv and
    UniqueBindingsInv
}

module spatiotemporal {
  import spatiotemporal_base.*

  action step = any {
    nondet fid = Set(1, 2, 3, 4).oneOf()
    any {
      insertFiber(fid),
      retireFiber(fid),
      removeFiber(fid),
      beginLoad(fid),
      provideDuringLoad(fid),
      finishLoad(fid),
      divertLoad(fid),
      leaveActive(fid),
      registerEffect(fid),
      startTask(fid),
      finishTask(fid),
      completeUnload(fid),
    },
    nondet eid = Set(1).oneOf()
    any {
      startEffectTeardown(eid),
      completeEffectTeardown(eid),
    },
  }
}
