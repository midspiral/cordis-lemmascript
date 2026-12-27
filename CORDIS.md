# Origin & Fidelity to the Cordis Spatiotemporal Composability Paper

## 1. Primary Source & Provenance

`cordis-lemmascript` is a **clean-slate, zero-dependency TypeScript library** built directly from the formal calculus in:

- **Paper:** Yifan Shi, Wei Zhang, and Tianyi Cui, *"A Programming Paradigm for Spatiotemporal Composability"*, 2026 — **[arXiv:2608.25512](https://arxiv.org/abs/2608.25512)**.
- **Authors' reference framework:** **[github.com/cordiverse/cordis](https://github.com/cordiverse/cordis)**.

**No source code was copied or ported from `cordis/packages/core`.** Every data structure, lifecycle guard, effect tracker, event emitter, and proof in this repository was designed from scratch around Sections 3–4 of the paper so that the executable TypeScript control plane could be verified directly in Dafny via [LemmaScript](https://github.com/midspiral/LemmaScript) and exhaustively model-checked in Quint / TLC via [`lemmascript-quint`](https://github.com/midspiral/lemmascript-quint).

---

## 2. Theory-to-Code Correspondence (Paper → `cordis-lemmascript`)

| Paper Construct (arXiv:2608.25512) | `cordis-lemmascript` Implementation | Formal Evidence |
|---|---|---|
| Effect context `∂Γ = Γ × (Γ → Γ)` & witnessed effects `𝔈*_Γ` (Def 2, Def 8, Thm 7) | [`src/effects.ts`](src/effects.ts) (`createManagedEffect`, `drainDisposersLifo`) & [`src/coeffect.ts`](src/coeffect.ts) (`createCoeffect`) | `Theorem_TableInsertThenRemoveExact`, `Theorem_EffectSingleTeardown` |
| Witnessed effect iterator `ℑ*_Γ` & LIFO recovery (Def 17–18, Thm 16) | Sync/async generator support (`function*` / `async function*`) in `ctx.effect()` | Partial-setup LIFO rollback & `test/core.test.ts` Test 5 |
| Coeffect context `Σ` & `get`/`set` (Def 19–20) | `ctx.provide(key, value)`, `ctx.get(key)`, `ctx.require(key)` in [`src/context.ts`](src/context.ts) | `canProvideBinding`, `UniqueBindingsInv` |
| Isolation realms `Σ_iso = (K ⇀ R) × (R ⇀ V_r)` & `K × R` pairing (Def 24–25, §4.4) | `ScopedKey { key, realm }` in [`src/kernel.ts`](src/kernel.ts) + immutable `Map` in `ctx.isolate(key, realm?)` | `Theorem_LocateOwnBindingExactRealm`, `RealmIsolationInv` (+ `bug_realm_leak.qnt`) |
| Right-biased monoidal interception `Σ_inter` `(M_k, ⊕_k, ε_k)` (Def 26–27) | Immutable metadata list in `ctx.intercept(key, meta)` & `ctx.resolveIntercept(key, merge)` | `test/core.test.ts` Test 4 & `examples/plugin-app.ts` |
| Coeffect `(V_k, A_k)`, observational equivalence `≃_k`, & Def 46 commutativity witness (Def 29, 31, 44, 46; p. 29) | `createTaggedRegistry` (`tableInsert`/`tableRemove`) + optional proof-carrying admission gate [`src/witness.ts`](src/witness.ts) | `Theorem_TableInsertInsertCommute`, `Theorem_TableInsertRemoveCommute`, `Theorem_TableRemoveRemoveCommute`, `Theorem_TablePermutationRecovery` + live Dafny witness verification on all p. 29 examples |
| Component `(d, p, e)` & Fiber `⟨d, p, e, π, σ, τ, θ, ω⟩` (Def 48–50) | `defineComponent({ inject, provides, validate, apply })` & `FiberRecord` / `Fiber` | `WellFormedRegistry` (Def 63) |
| 9-Rule Calculus (`O-Insert`, `O-Retire`, `O-Remove`, `L-Begin`, `L-Iter`, `L-Finish`, `L-Divert`, `L-Leave`, `L-Unload`) (§4.2) | Verified guards in [`src/kernel.ts`](src/kernel.ts) executed directly by [`src/context.ts`](src/context.ts) | `Theorem_Preservation_Insert`, `Theorem_Preservation_Remove`, `Theorem_UninstalledNeverReliedUpon` (Thm 64) |
| Dependent-before-provider guard `¬relied_n(γ)` & Resolution Coherence (Def 54, Thm 70–71) | `isReliedUpon`, `canBeginDrainEffects`, `canFinishLoad` / `canDivertLoad` | `Theorem_NoProviderUnloadWhileRelied`, `Theorem_LoadingFinishDivertPartition`, `DependentBeforeProviderInv` (+ `bug_no_relied_guard.qnt`) |
| Precedence `n ≺ m` & No-Deadlock Progress (Def 72, Thm 73, §6.5) | `fiberPrecedes` + `ctx.checkCycles()` | `Theorem_NoDeadlockProgress` (unbounded Dafny proof via rank induction) |
| Context access (Algorithm 6) | `locateServiceWalk` called by `ctx.require(key)` | `Theorem_LocateOwnBindingExactRealm` + live MBT `require()` probes |
| Inertial async lifecycle & failure (§4.4, Alg 1 & Alg 5) | `_runLoad`, `_runUnload`, `_runUpdate` + shared async teardown waiting & microtask barrier | `Theorem_NoUnloadWhileEffectPending`, `NoPrematureEffectUnloadInv` (+ `bug_353_teardown.qnt`) |

---

## 3. Deliberate Differences from the Paper & `cordis/packages/core`

| Dimension | Paper §5 / `cordis/packages/core` | `cordis-lemmascript` | Why |
|---|---|---|---|
| **Service access (`ctx.db` vs. `deps.db` / `ctx.require("db")`)** | Uses JS `Proxy` traps (`ServiceRegistry._handler`) and `createTraceable` `defSite`/`useSite` shadow proxies | Passes a frozen, statically typed `deps: Readonly<Pick<S, Deps[number]>>` directly into `apply(ctx, deps, config)` AND provides explicit `ctx.require(key)` (Alg 6) / `ctx.get(key)` | Zero `Proxy` overhead or magic, full compile-time TypeScript checking of declared dependencies `d`, eliminates cross-fiber `ctx` shadow confusion (§6.7), and allows verifying the actual runtime lookup in Dafny. |
| **Isolation & interception tables** | Prototype-chain inheritance (`Object.create(this[symbols.isolate])`) with in-place realm mutation | Explicit immutable `Map`s on derived `Context` instances + frozen `binding.realm` in `BindingRecord` | Eliminates Cordis's stale-realm `locate()` bug class (`provision.ctx[isolate]` vs. `provision.isolate`) by construction. |
| **Effect & coeffect witnesses (Paper p. 59)** | Explicitly left unchecked at runtime (*"What the operation does not check is the witness that `𝔈*_Γ` carries... The witness of a coeffect (Definition 46) is unchecked in the same way"*) | Optional subpath [`cordis-lemmascript/witness`](src/witness.ts) mechanically checks **both** Def 8 (revertibility) and Def 46 (commutativity up to `HostObsEquiv`) via LemmaScript + Dafny and binds live execution directly to the exact verified TypeScript (`createVerifiedCoeffectComponent`) | Brings mechanical checking of the paper's Def 8 & Def 46 witnesses to pure, value-oriented coeffects (snapshotting structured-cloneable state and arguments at the JS boundary) without bloating the zero-dependency core; arbitrary imperative effects outside this subset remain unwitnessed at runtime, and observational equivalence holds strictly for the proved observer interface (Paper Def 31; see [`VERIFICATION.md §4`](VERIFICATION.md#4-observational-equivalence-caveat-createtaggedregistryvalues) on `values().find()`). |
| **Async teardown race (Paper Alg 1 / PR `#353`) & setup-triggered unload (`#421`)** | Paper Algorithm 1 (`if not armed then return`) skips waiting on an in-flight teardown; sync teardown throws break idempotency | `EffectRecord` state machine (`setup → armed → tearing_down → disposed`) shares the in-flight teardown promise across concurrent callers and blocks `canCompleteUnload` until `countPendingEffects === 0` | Proved in Dafny (`Theorem_NoUnloadWhileEffectPending`), exhaustively checked in TLC (`bug_353_teardown.qnt`), and tested live in MBT. |
| **Component replacement (`replace`)** | Tears down live fiber in-place; broken replacement leaves fiber `FAILED` | `ctx.replace(old, next, { gate, rollbackOnFailure: true })` runs optional pre-activation gates before touching live fibers and automatically rolls back to `old` on load failure | Gives safe, transactional upgrades without fragile Node `loadCache` HMR hacks. |
| **Security events** | `emit`, `emitAsync`, `bail`, `bailAsync`, `cascade` | Adds monotonic deny-only `guard` dispatch (any `{ allow: false }` wins regardless of registration order) and enforces duplicate-`next()` checks in `cascade` everywhere | Prevents downstream plugins from weakening an earlier authorization refusal. |
