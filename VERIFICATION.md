# What Is Proved About `cordis-lemmascript`?

`cordis-lemmascript` combines four complementary layers of evidence: **unbounded Dafny proofs** directly over the executable kernel (`src/kernel.ts`), **exhaustive TLC model checking** of contract-linked async interleavings (`specs/spatiotemporal.qnt`), **live model-based testing** (`runQuintMBT`) driving the real `Context` / `Fiber` runtime, and an optional **proof-carrying coeffect admission gate** (`src/witness.ts`).

---

## 1. Unbounded Dafny Proofs (`proofs/src/kernel.dfy` & `proofs/spatiotemporal_laws.dfy`)

Verified by `npm run verify:dafny` (**109 verified, 0 errors, 0 `assume`, 0 axioms**; `lsc gen-check` enforces additions-only correspondence with [`src/kernel.ts`](src/kernel.ts)):

| Paper Result (arXiv:2608.25512) | Dafny Theorem (`proofs/spatiotemporal_laws.dfy`) | What It Guarantees (Unbounded) |
|---|---|---|
| **Def 8 (Revertibility)** | `Theorem_TableInsertThenRemoveExact` | `tableRemove(tableInsert(entries, tag, val), tag) == entries` for any fresh `tag`. |
| **Def 46 (Commutativity up to `≃_table`)** | `Theorem_TableInsertInsertCommute`, `Theorem_TableInsertRemoveCommute`, `Theorem_TableRemoveRemoveCommute` | Distinct-tag inserts commute up to `TableObsEquiv` (`tableHasTag` & `tableLookup`); distinct-tag insert/remove and remove/remove commute identically. |
| **Thm 43 (Permutation Recovery)** | `Theorem_TablePermutationRecovery` | Reverting interleaved distinct-tag operations in either order recovers the exact initial table. |
| **Def 63 & Thm 64 (Preservation)** | `Theorem_Preservation_Insert`, `Theorem_Preservation_Remove`, `Theorem_UninstalledNeverReliedUpon` | `O-Insert` and `O-Remove` preserve unique fiber IDs, tree parents, realm-local provision disjointness, and valid installed committed views `ω`. An uninstalled fiber is never named by any installed view. |
| **Thm 70 (Dependent-Before-Provider)** | `Theorem_NoProviderUnloadWhileRelied`, `Theorem_NoUnloadWhileTasksActive` | Any provider referenced by another installed fiber's `committed` view — or any fiber with `activeTasks > 0` — is blocked from draining effects or completing unload. |
| **Thm 71 (Resolution Coherence)** | `Theorem_LoadingFinishDivertPartition` | For any `loading` fiber, `canFinishLoad` and `canDivertLoad` are mutually exclusive and exhaustive. |
| **Algorithm 6 (Realm-Exact Locate)** | `Theorem_LocateOwnBindingExactRealm` | `locateServiceWalk` resolves own bindings strictly by frozen `(key, realm)` — eliminating cross-realm aliasing by construction. |
| **Thm 73 (Progress / No Deadlock)** | `Theorem_NoDeadlockProgress` | Under any strict topological rank ordering of committed dependencies (`provider ≺ consumer`), when unloading fibers have settled tasks and no non-unloading dependent remains, the highest-rank unloading fiber is never relied upon (`canBeginDrainEffects` holds — zero deadlock). |
| **Async Teardown (`#353` & `#421`)** | `Theorem_EffectSingleTeardown`, `Theorem_NoUnloadWhileEffectPending` | An effect cannot both start a fresh teardown and wait on a shared one; any owned effect not yet `disposed` makes `countPendingEffects > 0` and blocks `canCompleteUnload`. |

---

## 2. Exhaustive TLC Model Checking & Negative Controls (`specs/spatiotemporal.qnt`)

`specs/spatiotemporal.qnt` imports the auto-generated contracts [`src/kernel.contracts.qnt`](src/kernel.contracts.qnt) and explores a bounded 4-fiber topology:
- **Realm 0 chain:** `P1` (provides `"db"`) → `M2` (injects `"db"`, provides `"api"`) → `C3` (injects `"api"`)
- **Realm 1 isolated provider:** `P4` (provides `"db"` in realm 1)
- **Async concurrency:** `fiber.task()` pinning + manual-vs-unload `#353` async effect teardown + dynamic insert/retire/remove.

| Check | Result |
|---|---|
| `specs/spatiotemporal.qnt` (`Safety` = 7 invariants) | **1,677,825 states generated / 249,536 distinct states**, depth 38, **0 errors** (4s) |
| `specs/bug_no_relied_guard.qnt` (omits `!isReliedUpon`) | **Caught** (`DependentBeforeProviderInv` violated in both Quint sim & TLC) |
| `specs/bug_353_teardown.qnt` (omits `countPendingEffects == 0`) | **Caught** (`NoPrematureEffectUnloadInv` violated in both Quint sim & TLC) |
| `specs/bug_realm_leak.qnt` (ignores `realm` on resolve) | **Caught** (`RealmIsolationInv` violated in both Quint sim & TLC) |
| `npm run verify:mutate` (`lemmascript-quint mutate`) | **6/29 clauses killed, 0 errors** (kills `!hasBinding`, `allDepsSatisfied`, `!isReliedUpon`, `activeTasks === 0`, `canBeginDrainEffects`, `countPendingEffects === 0`) |

---

## 3. Live Model-Based Testing & Runtime Suites

- **Live MBT (`test/mbt.test.ts`):** `runQuintMBT` replays **60 adversarial Quint traces** directly against real `Context` / `Fiber` instances (with real `ctx.use`, `ctx.provide`, `ctx.isolate`, `ctx.effect`, `fiber.task`, and `fiber.dispose`), verifying live Algorithm 6 `ctx.require()` calls, `#353` teardowns, task pinning, and kernel state conformance with zero state repair.
- **Unit & Concurrency Suite (`test/core.test.ts`):** 11 tests covering reactive `provide`/`inject`, 3-fiber chain teardown, isolation & joined realms, monoidal `intercept`, sync/async generators, `#353`, `#421`, sync-throw idempotency, `EventEmitter` (including duplicate-`next()` guard and monotonic `guard`), `fiber.update()` superseding, `createCoeffect` & `createTaggedRegistry`, transactional `ctx.replace()` rollback, cycle detection, and compiled `dist/index.js` ESM import.
- **Proof-Carrying Witness Gate (`test/witness.test.ts`):** verifies real LemmaScript + Dafny admission/rejection of all five Paper p. 29 candidates (`tagged-table` ✓ vs. `broken-inverse`, `bare-set-untagged`, `ordered-middleware-chain`, `axiom-smuggler` ✗) plus static audit tests.

---

## 4. Trusted Computing Base (TCB) & Scope Limitations

1. **LemmaScript translation and modeling assumptions (`lsc gen` / `lsc gen-check`):** LemmaScript verifies a value-oriented mathematical model (e.g., unbounded `int` and immutable sequences) rather than full ECMAScript/IEEE-754 semantics — see [LemmaScript `MODEL.md`](https://github.com/midspiral/LemmaScript/blob/main/MODEL.md) for the exact discrepancies and ongoing limitations.
2. **Async glue in `src/context.ts` and `src/effects.ts`:** The pure kernel guards in `src/kernel.ts` are proved in Dafny, while the JavaScript `Promise`/microtask orchestration calling them is checked empirically via Quint/TLC, live `runQuintMBT`, and regression tests.
3. **Unwitnessed user code in core mode:** When using the zero-dependency core (`"cordis-lemmascript"`) without `"cordis-lemmascript/witness"`, user-supplied `ctx.effect()` disposers and arbitrary external I/O outside `ctx` remain the application's responsibility (Paper §6.1).
4. **In-process execution:** Core fibers run in the same JS runtime (like Cordis); isolating untrusted code requires an OS/Worker boundary outside the language runtime (Paper §6.3).
5. **Verification tooling:** Dafny, Z3, Quint, Apalache, TLC, and the static purity/axiom audit in `src/witness.ts`.
