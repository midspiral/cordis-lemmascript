# `cordis-lemmascript` — Formally Verified Spatiotemporal Composability in TypeScript

[![Verify](https://github.com/midspiral/cordis-lemmascript/actions/workflows/verify.yml/badge.svg)](https://github.com/midspiral/cordis-lemmascript/actions/workflows/verify.yml)

A zero-dependency TypeScript library for **spatiotemporal composability** (revertible effects, reactive dependency injection, isolation realms, interception metadata, scoped events, and transactional replacement), built clean-slate from the formal calculus of Shi, Zhang, and Cui (*"A Programming Paradigm for Spatiotemporal Composability"*, [arXiv:2608.25512](https://arxiv.org/abs/2608.25512)).

Unlike the reference `cordis` runtime — which relies on JS `Proxy` traps and leaves the paper's formal witnesses unchecked — `cordis-lemmascript` executes a Dafny-verified pure kernel ([`src/kernel.ts`](src/kernel.ts)) directly at runtime, has **zero runtime dependencies** in its portable core, and ships an optional LemmaScript + Dafny admission gate (`cordis-lemmascript/witness`) that mechanically checks the paper's **Def 8 (revertibility)** and **Def 46 (commutativity)** witnesses before live activation.

[Paper Fidelity & Differences](CORDIS.md) · [What Is Proved?](VERIFICATION.md) · [Tutorial](TUTORIAL.md)

---

## What Is Proved?

- **Dafny (109 VCs, 0 errors, 0 assumes, 0 axioms)** verifies the actual executable kernel ([`src/kernel.ts`](src/kernel.ts) → [`proofs/src/kernel.dfy`](proofs/src/kernel.dfy)) plus [`proofs/spatiotemporal_laws.dfy`](proofs/spatiotemporal_laws.dfy) covering:
  - **Paper Def 8, Def 46 & Thm 43:** exact left-inverse recovery, forward/forward, forward/inverse, and inverse/inverse commutativity, and permutation-invariant recovery for the tagged-entry table backing `createTaggedRegistry`.
  - **Paper Thm 64 (Preservation):** `O-Insert` and `O-Remove` preserve registry well-formedness (`WellFormedRegistry`) and valid committed views `ω`.
  - **Paper Thm 70–71 (Spatial Composability):** dependent-before-provider unload ordering (`!isReliedUpon`), RCU task pinning (`activeTasks === 0`), loading finish/divert dichotomy, and frozen-realm `locateServiceWalk` (Alg 6).
  - **Paper Thm 73 (Progress):** under acyclic precedence `≺`, unloading chains never deadlock on the `¬relied_n` guard.
  - **Async Effect Safety (Cordis PR `#353` & `#421`):** single teardown execution, shared waiting on in-flight teardowns, and blocking fiber unload until `countPendingEffects === 0`.
- **Quint & Exhaustive TLC** check **7 global safety invariants** across a 4-fiber topology (`P1 → M2 → C3` in Realm 0 + isolated `P4` in Realm 1, tasks, and concurrent `#353` effect teardowns) over **249,536+ distinct states**, plus **4/4 negative controls caught** in both simulation and TLC (`bug_no_relied_guard`, `bug_353_teardown`, `bug_realm_leak`, `bug_double_teardown`).
- **Live Model-Based Testing (`runQuintMBT`)** replays **60 adversarial Quint traces** directly against the real `Context` / `Fiber` runtime, observing fiber liveness, tasks, and pending effects directly from `ctx.inspectKernel()` (plus `fiber.isDisposed`, `disposeFn.disposed`, and live Algorithm 6 `ctx.require()` checks) with zero state repair.
- **Proof-Carrying Coeffect Admission (`cordis-lemmascript/witness`)** mechanically verifies real TypeScript coeffects against immutable Paper Def 8 & Def 46 obligations via `lsc gen-check` + `dafny verify --verify-included-files`, and binds activation directly to live execution of the exact verified `sourceTs` (`createVerifiedCoeffectComponent`).

See [VERIFICATION.md](VERIFICATION.md) for the full evidence table and trust boundaries.

---

## Using as a Library (From Source)

`cordis-lemmascript` has **zero runtime dependencies** (`package.json` has no `dependencies` block). Its core entrypoint (`"."`) compiles cleanly with `"types": []` (`tsconfig.portable.json`) and runs in Node.js, Bun, Deno, browsers, and Cloudflare Workers.

### 1. Add to your `package.json`

From a local sibling checkout:

```json
{
  "dependencies": {
    "cordis-lemmascript": "file:../cordis-lemmascript"
  }
}
```

Or directly from GitHub:

```json
{
  "dependencies": {
    "cordis-lemmascript": "github:midspiral/cordis-lemmascript"
  }
}
```

### 2. Import directly in TypeScript (Node 24+, Vite, Bun, Deno, esbuild)

```ts
import {
  Context,
  EventEmitter,
  createTaggedRegistry,
  defineComponent,
  type GuardDecision,
  type TaggedRegistry,
} from "cordis-lemmascript";

interface Services {
  router: {
    routes: TaggedRegistry<{ path: string; handle: () => string }>;
    events: EventEmitter<{ guard(path: string): GuardDecision }>;
  };
  auth: { canAccess(path: string, role: string): GuardDecision };
}

const ctx = new Context<Services>();

// Consumer mounted BEFORE its providers stays `inactive` until both are ready
const AdminPlugin = defineComponent<Services, readonly ["router", "auth"]>({
  name: "admin",
  inject: ["router", "auth"],
  apply(c, deps) {
    const policy = c.resolveIntercept<{ role?: string }>("auth");
    // Registered via `ctx.effect` — auto-reverted on unload!
    deps.router.routes.register(c, { path: "/admin", handle: () => "200 OK" });
    deps.router.events.on(c, "guard", (path) =>
      path === "/admin" ? deps.auth.canAccess(path, policy.role ?? "guest") : undefined,
    );
    return () => {
      // Paper Thm 70: `deps.router` and `c.require("router")` remain valid during teardown!
      c.require("router");
    };
  },
});

ctx.intercept("auth", { role: "admin" }).use(AdminPlugin);

const routerFiber = ctx.use(
  defineComponent<Services>({
    name: "router",
    provides: ["router"],
    apply(c) {
      c.provide("router", {
        routes: createTaggedRegistry("routes"),
        events: new EventEmitter({ scopeKey: "router" }),
      });
    },
  }),
);
const authFiber = ctx.use(
  defineComponent<Services>({
    name: "auth",
    provides: ["auth"],
    apply(c) {
      c.provide("auth", {
        canAccess: (_path, role) =>
          role === "admin" ? { allow: true } : { allow: false, reason: "admin required" },
      });
    },
  }),
);

await ctx.quiesce(); // AdminPlugin is now active!

// Isolated staging realm for `"router"` — shares `"auth"`, zero route bleed
const staging = ctx.isolate("router");

// Transactional replacement with automatic rollback on failure
await ctx.replace(AuthV1, AuthV2);

// Dependent-before-provider teardown: AdminPlugin unloads cleanly before router tears down
await routerFiber.dispose();
await authFiber.dispose();
```

### 3. Plain Node.js ESM (compiled `dist/`)

```sh
npm run build:lib   # emits dist/index.js, dist/index.d.ts, dist/witness.js, dist/witness.d.ts
```

Then import `"cordis-lemmascript/dist"` (or `"cordis-lemmascript/dist/witness"` for the optional Node.js LemmaScript/Dafny admission gate).

### 4. Optional Proof-Carrying Coeffect Admission (`cordis-lemmascript/witness`)

```ts
import { createVerifiedCoeffectComponent, createWitnessGate } from "cordis-lemmascript/witness";

const gate = createWitnessGate();
// Mechanically checks Paper Def 8 (revertibility) & Def 46 (commutativity) via LemmaScript + Dafny
// BEFORE touching any live fiber, and binds execution directly to the exact verified TypeScript:
const nextStore = createVerifiedCoeffectComponent({
  key: "store",
  candidate: TAGGED_TABLE_CANDIDATE,
  initState: () => ({ entries: [] }),
});
const result = await ctx.replace(CurrentStore, nextStore, { gate });
```

See [`examples/plugin-app.ts`](examples/plugin-app.ts) and [`examples/witness-coeffects.ts`](examples/witness-coeffects.ts) for complete runnable demos.

---

## Layout

```
src/kernel.ts                  Dafny-verified pure spatiotemporal calculus, Alg-6 locate, effect guards & tagged table
src/kernel.contracts.qnt       Auto-generated Quint contracts (`lemmascript-quint check src/kernel.ts`)
src/effects.ts                 Revertible effects & sync/async generator iterators (#353 shared teardown & #421 barrier)
src/coeffect.ts                First-class Paper Def 29 structured coeffects & verified `createTaggedRegistry`
src/events.ts                  Revertible realm-scoped `EventEmitter` (`emit`, `emitAsync`, `bail`, `bailAsync`, `cascade`, `guard`)
src/context.ts                 Zero-Proxy `Context<S>` & inertial `Fiber<S, T>` runtime (`use`, `provide`, `inject`, `isolate`, `intercept`, `replace`, `task`, `update`, `checkCycles`)
src/index.ts                   Portable zero-dependency public library entrypoint (`"types": []` verified)
src/witness.ts                 Optional Node.js LemmaScript + Dafny Def 8 & Def 46 admission gate (`cordis-lemmascript/witness`)
proofs/src/kernel.dfy          LemmaScript-generated Dafny verified via `lsc gen-check` (0 assumes, 0 axioms)
proofs/spatiotemporal_laws.dfy Unbounded Dafny proofs of Paper Def 8, Def 46, Thms 43/64/70/71/73 & #353/#421 (109 total VCs)
specs/spatiotemporal.qnt       Contract-linked 4-fiber + realm-isolation + task + #353 Quint/TLC spec (7 safety invariants)
specs/bug_*.qnt                4 targeted negative controls (`bug_no_relied_guard`, `bug_353_teardown`, `bug_realm_leak`, `bug_double_teardown`)
test/core.test.ts              12 unit, concurrency, generator, #353/#421, EventEmitter, update, replace, lifecycle regression & `dist/` ESM tests
test/mbt.test.ts               Live `runQuintMBT` replaying 60 adversarial Quint traces against real `Context`/`Fiber`
test/witness.test.ts           Real LemmaScript + Dafny verification of Paper p. 29 taxonomy & pipeline example
examples/plugin-app.ts         Runnable zero-dependency modular request router / auth pipeline example
examples/witness-coeffects.ts  Runnable Paper p. 29 proof-carrying coeffect admission demo
scripts/verify.mjs             Unified verification runner
CORDIS.md                      Provenance, arXiv:2608.25512 mapping table & deliberate differences from `cordis`
VERIFICATION.md                What is proved, model bounds, test evidence & TCB
TUTORIAL.md                    Hands-on walkthrough
```

---

## Commands

Requires Node.js 24+ for direct TypeScript execution. Formal checks additionally require Dafny 4.11+, Quint 0.32+, and sibling checkouts of `../LemmaScript` and `../lemmascript-quint` (or `LEMMASCRIPT_ROOT` / `LEMMASCRIPT_QUINT_ROOT`).

```sh
npm run build            # Strict typecheck + portable (`types: []`) check + emit dist/
npm run test             # Build dist/ and run core unit, concurrency & regression suite (12 tests)
npm run example:app      # Run zero-dependency modular HTTP/auth pipeline example
npm run example:witness  # Run Paper p. 29 proof-carrying coeffect witness & live execution demo
npm run verify:dafny     # lsc gen-check + axiom-free check + Dafny (109 VCs, 0 errors)
npm run verify:quint     # Emit/typecheck contracts + 500-trace Quint sim + 4 negative controls
npm run verify:tlc       # Exhaustive TLC + 4 TLC negative controls
npm run verify:mutate    # Contract mutation testing against specs/spatiotemporal.qnt
npm run test:mbt         # Live Quint MBT (60 traces against real Context/Fiber)
npm run test:witness     # Real LemmaScript + Dafny witness gate & example tests
npm run verify           # Run all checks (typecheck, portable, dist, Dafny, Quint, core, MBT, witness)
npm run verify:all       # Everything including exhaustive TLC
```
