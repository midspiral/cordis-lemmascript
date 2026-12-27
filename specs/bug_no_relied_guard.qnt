// Negative Control 1: Omits `!isReliedUpon` in `completeUnload` (breaks Paper Thm 70).
// MUST violate `DependentBeforeProviderInv`!
module bug_no_relied_guard {
  import kernel_contracts.* from "../src/kernel.contracts"
  import spatiotemporal_base.* from "./spatiotemporal"

  action buggyCompleteUnload(fid: int): bool = {
    val f = getFiber(fibers, fid)
    val nextPhase = if (f.retired) "disposed" else "inactive"
    val relied = isReliedUpon(fibers, fid)
    all {
      fid > 0,
      hasFiber(fibers, fid),
      f.phase == "unloading",
      f.activeTasks == 0,
      countPendingEffects(effects, fid) == 0,
      // BUG: omits `!isReliedUpon(fibers, fid)`!
      fibers' = updateFiber(fibers, fid, { ...f, phase: nextPhase, committed: [] }),
      bindings' = removeBindingsOf(bindings, fid),
      effects' = effects,
      nextEffectId' = nextEffectId,
      providerUnloadedWhileRelied' = providerUnloadedWhileRelied + (if (relied) 1 else 0),
      unloadedWithPendingEffect' = unloadedWithPendingEffect,
      unloadedWithActiveTask' = unloadedWithActiveTask,
      doubleTeardownCount' = doubleTeardownCount,
      crossRealmBindCount' = crossRealmBindCount,
    }
  }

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
      buggyCompleteUnload(fid),
    },
  }
}
