# `cordis-lemmascript` — Formally Verified Spatiotemporal Composability in TypeScript

[![Verify](https://github.com/midspiral/cordis-lemmascript/actions/workflows/verify.yml/badge.svg)](https://github.com/midspiral/cordis-lemmascript/actions/workflows/verify.yml)

A zero-dependency TypeScript library for **spatiotemporal composability** (revertible effects, reactive dependency injection, isolation realms, interception metadata, scoped events, and transactional replacement), built clean-slate from the formal calculus of Shi, Zhang, and Cui (*"A Programming Paradigm for Spatiotemporal Composability"*, [arXiv:2608.25512](https://arxiv.org/abs/2608.25512)).

Unlike the reference `cordis` runtime — which relies on JS `Proxy` traps and leaves the paper's formal witnesses unchecked — `cordis-lemmascript` executes a Dafny-verified pure kernel ([`src/kernel.ts`](src/kernel.ts)) directly at runtime, has **zero runtime dependencies** in its portable core, and ships an optional LemmaScript + Dafny admission gate (`cordis-lemmascript/witness`) that mechanically checks the paper's **Def 8 (revertibility)** and **Def 46 (commutativity)** witnesses before live activation.

[Paper Fidelity & Differences](CORDIS.md) · [What Is Proved?](VERIFICATION.md) · [Tutorial](TUTORIAL.md)

---

## What Is Proved?

- **Dafny (109 VCs, 0 errors, 0 assumes, 0 axioms)** verifies the LemmaScript-translated value model of the pure kernel ([`src/kernel.ts`](src/kernel.ts) → [`proofs/src/kernel.dfy`](proofs/src/kernel.dfy), enforced additions-only via `lsc gen-check`) plus [`proofs/spatiotemporal_laws.dfy`](proofs/spatiotemporal_laws.dfy) covering:
  - **Paper Def 8, Def 46 & Thm 43:** exact left-inverse recovery, forward/forward, forward/inverse, and inverse/inverse commutativity (under tag lookup `tableLookup`), and permutation-invariant recovery for the tagged-entry table backing `createTaggedRegistry`.
  - **Paper Thm 64 (Preservation):** `O-Insert` and `O-Remove` preserve registry well-formedness (`WellFormedRegistry`) and valid committed views `ω`.
  - **Paper Thm 70–71 (Spatial Composability):** dependent-before-provider unload ordering (`!isReliedUpon`), RCU task pinning (`activeTasks === 0`), loading finish/divert dichotomy, and frozen-realm `locateServiceWalk` (Alg 6).
  - **Paper Thm 73 (Progress):** under acyclic precedence `≺`, unloading chains never deadlock on the `¬relied_n` guard.
  - **Effect-Lifecycle Guards (Cordis PR `#353` & `#421`):** kernel guards forbid starting a second teardown while one is in flight and block unload completion while `countPendingEffects > 0` (async `Promise` sharing and microtask barriers in `src/effects.ts` are checked by TLC, live MBT, and `test/core.test.ts`).
- **Quint & Exhaustive TLC** check **7 global safety invariants** across a bounded 4-fiber topology (`P1 → M2 → C3` in Realm 0 + isolated `P4` in Realm 1, tasks, and concurrent `#353` effect teardowns) over **249,536 distinct states** (`1,677,825` generated, depth `38`, 0 errors), plus **4/4 negative controls caught** in both simulation and TLC (`bug_no_relied_guard`, `bug_353_teardown`, `bug_realm_leak`, `bug_double_teardown`).
- **Live Model-Based Testing (`runQuintMBT`)** replays **60 adversarial Quint traces (1,740 steps)** directly against the real `Context` / `Fiber` runtime, observing fiber liveness, tasks, and pending effects directly from `ctx.inspectKernel()` (plus `fiber.isDisposed`, `disposeFn.disposed`, and live Algorithm 6 `ctx.require()` checks) with zero state repair.
- **Proof-Carrying Coeffect Admission (`cordis-lemmascript/witness`)** mechanically verifies pure, value-oriented TypeScript coeffects against immutable Paper Def 8 & Def 46 obligations via `lsc gen-check` + `dafny verify --verify-included-files`, and binds activation directly to live execution of the exact verified `sourceTs` (`createVerifiedCoeffectComponent`, snapshotting structured-cloneable state and arguments via `structuredClone`).

**Verification boundary:** LemmaScript compiles the pure decision/table kernel ([`src/kernel.ts`](src/kernel.ts)) to Dafny and enforces additions-only correspondence via `lsc gen-check`, while the unbounded theorems are proved in [`proofs/spatiotemporal_laws.dfy`](proofs/spatiotemporal_laws.dfy). The imperative async runtime around that kernel — `Promise` orchestration, microtasks, callbacks, and mutable JS objects in [`src/context.ts`](src/context.ts), [`src/effects.ts`](src/effects.ts), [`src/events.ts`](src/events.ts), and [`src/witness.ts`](src/witness.ts) — is **not** verified in Dafny; it is checked by Quint/TLC (over the extracted [`src/kernel.contracts.qnt`](src/kernel.contracts.qnt) contracts), live MBT, and regression tests. See [VERIFICATION.md](VERIFICATION.md) for the full evidence table, the `values().find()` observational-equivalence caveat, and trust boundaries.

---

## Quick Start

Run the zero-dependency modular pipeline demo immediately with **Node.js 24+ only** (no sibling checkouts or `npm install` needed):

```sh
git clone https://github.com/midspiral/cordis-lemmascript
cd cordis-lemmascript
npm run example:app
```

To build `dist/` and run the core unit/regression suite (`test/core.test.ts`), the `npm run build` and `npm run test` scripts invoke TypeScript (`tsc`) and `@types/node` (for `src/witness.ts`) from the sibling [`LemmaScript`](https://github.com/midspiral/LemmaScript) checkout (`LEMMASCRIPT_ROOT`, default `../LemmaScript`) so this repository keeps zero `node_modules` / `devDependencies`. If you have TypeScript 5.8+ (`tsc`) and `@types/node` installed locally (under `./node_modules/@types`), you can run them standalone without cloning `LemmaScript`:

```sh
tsc -p tsconfig.lib.json && node --test test/core.test.ts
```

For the full formal suite (`verify:dafny`, `verify:quint`, `verify:tlc`, `test:mbt`, `test:witness`), also clone and build sibling checkouts of [`midspiral/LemmaScript`](https://github.com/midspiral/LemmaScript) and [`midspiral/lemmascript-quint`](https://github.com/midspiral/lemmascript-quint) alongside Dafny 4.11+, Quint 0.32+, and Java 21 (for TLC).

---

## Using as a Library

`cordis-lemmascript` has **zero runtime dependencies** (`package.json` has no `dependencies` block). Its core entrypoint (`"."`) compiles cleanly with `"types": []` (`tsconfig.portable.json`) and runs in Node.js, Bun, Deno, browsers, and Cloudflare Workers.

### 1. Choosing an entrypoint (TypeScript source vs. compiled `dist/`)

- **Bun, Deno, Vite, esbuild, and other TS bundlers** can import TypeScript source directly via `"cordis-lemmascript"` (`./src/index.ts`) from a local checkout (`"file:../cordis-lemmascript"`) or GitHub (`"github:midspiral/cordis-lemmascript"`).
- **Node.js 24+:** Node's built-in type stripping intentionally [rejects direct `.ts` execution inside `node_modules/`](https://nodejs.org/docs/latest-v24.x/api/typescript.html). For plain Node.js, either:
  - import `./src/index.ts` via a relative path outside `node_modules/`, **or**
  - emit compiled ESM with `npm run build:lib` (or `tsc -p tsconfig.lib.json`) and import `"cordis-lemmascript/dist"` (and `"cordis-lemmascript/dist/witness"` for the optional Node witness gate).

### 2. Core example

```ts
import {
  Context,
  EventEmitter,
  createTaggedRegistry,
  defineComponent,
  type GuardDecision,
  type TaggedRegistry,
} from "cordis-lemmascript"; // or "./dist/index.js" in plain Node.js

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

const AuthV1 = defineComponent<Services>({
  name: "auth-v1",
  provides: ["auth"],
  apply(c) {
    c.provide("auth", {
      canAccess: (_path, role) =>
        role === "admin" ? { allow: true } : { allow: false, reason: "admin required" },
    });
  },
});

const AuthV2 = defineComponent<Services>({
  name: "auth-v2",
  provides: ["auth"],
  apply(c) {
    c.provide("auth", {
      canAccess: (path, role) =>
        role === "admin" && path.startsWith("/admin")
          ? { allow: true }
          : { allow: false, reason: "strict admin policy" },
    });
  },
});

const authFiber = ctx.use(AuthV1);

await ctx.quiesce(); // AdminPlugin is now active!

// Isolated staging realm for `"router"` — shares `"auth"`, zero route bleed
const staging = ctx.isolate("router");
staging.get("router"); // undefined (isolated from root's router)

// Transactional replacement with automatic rollback on failure
await ctx.replace(AuthV1, AuthV2);

// Dependent-before-provider teardown: AdminPlugin unloads cleanly before router tears down
await routerFiber.dispose();
await authFiber.dispose();
```

### 3. Optional Proof-Carrying Coeffect Admission (`cordis-lemmascript/witness`)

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

- `npm run example:app` requires **Node.js 24+ only**.
- `npm run build` and `npm run test` invoke `tsc` (and `@types/node` for `src/witness.ts`) from the sibling `../LemmaScript` checkout (`LEMMASCRIPT_ROOT`, default `../LemmaScript`); with TypeScript 5.8+ and `@types/node` installed locally, you can run `tsc -p tsconfig.lib.json && node --test test/core.test.ts` directly.
- Formal checks (`verify:*`, `test:mbt`, `test:witness`, `example:witness`) additionally require Dafny 4.11+, Quint 0.32+, Java 21 (for TLC), and built sibling checkouts of `../LemmaScript` and `../lemmascript-quint` (or `LEMMASCRIPT_ROOT` / `LEMMASCRIPT_QUINT_ROOT`).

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
