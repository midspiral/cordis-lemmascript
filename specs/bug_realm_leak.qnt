// Negative Control 3: Ignores `realm` during provider lookup (reproduces Cordis Issue #1 realm leak!).
// MUST violate `RealmIsolationInv`!
module bug_realm_leak {
  import kernel_contracts.* from "../src/kernel.contracts"
  import spatiotemporal_base.* from "./spatiotemporal"

  pure def buggyResolveIgnoringRealm(fs: List[FiberRecord], bs: List[BindingRecord], k: str): int =
    bs.foldl(-1, (acc, b) =>
      if (b.key == k and isFiberReadyById(fs, b.providerId)) b.providerId else acc
    )

  action buggyBeginLoad(fid: int): bool = {
    val f = getFiber(fibers, fid)
    val view = f.inject.foldl([], (acc, sk) =>
      acc.append({ key: sk.key, realm: sk.realm, providerId: buggyResolveIgnoringRealm(fibers, bindings, sk.key) })
    )
    val allFound = view.foldl(true, (acc, v) => acc and v.providerId >= 0)
    val wrongRealm = view.foldl(false, (acc, v) =>
      acc or not(hasBindingOwnedBy(bindings, v.providerId, v.key, v.realm))
    )
    all {
      fid > 0,
      hasFiber(fibers, fid),
      f.phase == "inactive",
      not(f.retired),
      allFound,
      // BUG: binds consumer in realm 0 to provider in realm 1!
      fibers' = updateFiber(fibers, fid, { ...f, phase: "loading", committed: view }),
      bindings' = bindings,
      effects' = effects,
      nextEffectId' = nextEffectId,
      providerUnloadedWhileRelied' = providerUnloadedWhileRelied,
      unloadedWithPendingEffect' = unloadedWithPendingEffect,
      unloadedWithActiveTask' = unloadedWithActiveTask,
      doubleTeardownCount' = doubleTeardownCount,
      crossRealmBindCount' = crossRealmBindCount + (if (wrongRealm) 1 else 0),
    }
  }

  action step = any {
    nondet fid = Set(2, 4).oneOf()
    any {
      insertFiber(fid),
      buggyBeginLoad(fid),
      provideDuringLoad(fid),
      finishLoad(fid),
    },
  }
}
