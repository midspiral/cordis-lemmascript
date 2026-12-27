// Negative Control 4: Omits `canStartEffectTeardown(e)` in `startEffectTeardown`,
// allowing an effect already tearing down or disposed to start teardown a second time.
// MUST violate `SingleTeardownInv`!
module bug_double_teardown {
  import kernel_contracts.* from "../src/kernel.contracts"
  import spatiotemporal_base.* from "./spatiotemporal"

  action buggyStartEffectTeardown(eid: int): bool = {
    val e = getEffect(effects, eid)
    val prevStarts = if (teardownStarts.keys().contains(eid)) teardownStarts.get(eid) else 0
    all {
      e.id == eid,
      // BUG: omits `canStartEffectTeardown(e)`!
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

  action step = any {
    nondet fid = Set(1).oneOf()
    any {
      insertFiber(fid),
      beginLoad(fid),
      provideDuringLoad(fid),
      finishLoad(fid),
      registerEffect(fid),
    },
    nondet eid = Set(1).oneOf()
    any {
      buggyStartEffectTeardown(eid),
      completeEffectTeardown(eid),
    },
  }
}
