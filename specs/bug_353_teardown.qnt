// Negative Control 2: Omits `countPendingEffects == 0` in `completeUnload`
// (reproduces Cordis Paper Algorithm 1 / PR #353 async teardown race!).
// MUST violate `NoPrematureEffectUnloadInv`!
module bug_353_teardown {
  import kernel_contracts.* from "../src/kernel.contracts"
  import spatiotemporal_base.* from "./spatiotemporal"

  action buggyCompleteUnload(fid: int): bool = {
    val f = getFiber(fibers, fid)
    val nextPhase = if (f.retired) "disposed" else "inactive"
    val pendingEff = hasActiveEffectFor(effects, fid)
    all {
      fid > 0,
      hasFiber(fibers, fid),
      canBeginDrainEffects(fibers, f),
      // BUG (#353): does not wait for effects in `tearing_down`!
      fibers' = updateFiber(fibers, fid, { ...f, phase: nextPhase, committed: [] }),
      bindings' = removeBindingsOf(bindings, fid),
      effects' = effects,
      nextEffectId' = nextEffectId,
      providerUnloadedWhileRelied' = providerUnloadedWhileRelied,
      unloadedWithPendingEffect' = unloadedWithPendingEffect + (if (pendingEff) 1 else 0),
      unloadedWithActiveTask' = unloadedWithActiveTask,
      doubleTeardownCount' = doubleTeardownCount,
      crossRealmBindCount' = crossRealmBindCount,
    }
  }

  action step = any {
    nondet fid = Set(1, 2).oneOf()
    any {
      insertFiber(fid),
      retireFiber(fid),
      beginLoad(fid),
      provideDuringLoad(fid),
      finishLoad(fid),
      leaveActive(fid),
      registerEffect(fid),
      buggyCompleteUnload(fid),
    },
    nondet eid = Set(1, 2).oneOf()
    any {
      startEffectTeardown(eid),
      completeEffectTeardown(eid),
    },
  }
}
