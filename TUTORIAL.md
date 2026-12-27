# `cordis-lemmascript` Tutorial

A hands-on guide to spatiotemporal composability — building live, dynamically composable TypeScript applications where cleanup is automatic, dependencies react automatically, and optional proof gates enforce formal invariants before activation.

---

## 1. Two Dimensions of Dynamic Composition

Every dynamic plugin system or extensible runtime faces two orthogonal problems (Shi, Zhang, Cui, [arXiv:2608.25512](https://arxiv.org/abs/2608.25512)):

1. **Temporal composability (Time):** When a plugin is unloaded or reloaded, every route, event listener, service binding, timer, or resource it registered must revert cleanly — without leaking or disturbing unrelated plugins.
2. **Spatial composability (Space):** Plugins depend on services provided by other plugins. A consumer must wait until all of its dependencies are active, stay bound to a consistent view while running, and unload *before* its provider tears down.

`cordis-lemmascript` implements both in a zero-dependency TypeScript library whose state machine ([`src/kernel.ts`](src/kernel.ts)) is verified in Dafny and exhaustively model-checked in Quint / TLC.

---

## 2. Core Primitives in 5 Minutes

### Reactive `provide` & `inject`

Start with a typed service map `S` and a root `Context<S>`:

```ts
import { Context, defineComponent } from "cordis-lemmascript";

interface Services {
  db: { query(sql: string): string[] };
  users: { list(): string[] };
}

const ctx = new Context<Services>();

// Consumer mounted BEFORE its provider stays `inactive` until `db` appears:
const UsersService = defineComponent<Services, readonly ["db"]>({
  name: "users",
  inject: ["db"],
  provides: ["users"],
  apply(c, deps) {
    // `deps.db` is statically typed AND frozen for this episode (including teardown!)
    c.provide("users", { list: () => deps.db.query("SELECT name FROM users") });
    return () => {
      // `c.require("db")` is STILL valid here — guaranteed by Paper Theorem 70!
      deps.db.query("/* flush users cache */");
    };
  },
});

const usersFiber = ctx.use(UsersService);
await ctx.quiesce();
console.log(usersFiber.state); // "inactive" (missing: ["db"])

// Provide `db` -> `usersFiber` activates reactively!
const dbFiber = ctx.use(
  defineComponent<Services>({
    name: "postgres",
    provides: ["db"],
    apply(c) {
      c.provide("db", { query: (sql) => [sql] });
    },
  }),
);
await ctx.quiesce();
console.log(usersFiber.state); // "active"

// Disposing `dbFiber` unloads `usersFiber` FIRST, then tears down `db`:
await dbFiber.dispose();
console.log(usersFiber.state); // "inactive"
```

### Revertible Effects & Effect Iterators (`ctx.effect`)

`ctx.effect()` accepts plain sync/async disposers **and** sync/async generator iterators (Paper Def 17). Yielded inverses revert in strict LIFO order, and if a later step throws, earlier inverses roll back automatically:

```ts
ctx.effect(function* () {
  const handle = openResource();
  yield () => handle.close();

  const subscription = subscribe(handle);
  yield () => subscription.unsubscribe();
  // Unloading runs: unsubscribe() FIRST, then handle.close()!
});
```

Concurrent calls to `dispose()` (such as a manual `dispose()` racing fiber unload — Cordis PR `#353`) share the exact same in-flight teardown promise; the fiber cannot complete unloading until every owned effect finishes tearing down.

### Isolation (`ctx.isolate`) & Interception (`ctx.intercept`)

- **`ctx.isolate("db")`:** Creates an immutable child context where `"db"` resolves in a fresh realm without mutating the parent context. Pass a shared `Symbol` to two `isolate()` calls to join their realms.
- **`ctx.intercept("auth", { requireRole: "admin" })`:** Attaches right-biased monoidal metadata to child contexts without triggering any reload. Providers consult `c.resolveIntercept("auth", merge)` at call time.

### Scoped Events & Monotonic Guards (`EventEmitter`)

Every `events.on(ctx, ...)` registers through `ctx.effect()`, so unloading a component removes all of its listeners automatically:

```ts
import { EventEmitter, type GuardDecision } from "cordis-lemmascript";

const bus = new EventEmitter<{
  guard(path: string): GuardDecision;
  handle(path: string, next: () => string): string;
}>({ scopeKey: "router" });

bus.on(ctx, "guard", (path) =>
  path.startsWith("/admin") ? { allow: false, reason: "denied" } : undefined,
);
bus.on(ctx, "handle", (path, next) => `[logged] ${next()}`);

const decision = await bus.guard("guard", "/admin"); // { allow: false, reason: "denied" }
```

### Transactional Replacement (`ctx.replace`) & RCU Task Pinning (`fiber.task`)

- Wrap in-flight requests in `fiber.task(async () => ...)` so unloading waits for active work to finish (`fiber.signal` aborts immediately so tasks can exit promptly).
- Upgrade a live component with `await ctx.replace(OldComp, NewComp, { gate })`:
  1. Optional `gate` runs **before** any live fiber is touched.
  2. If `NewComp` fails validation or throws during load, `ctx.replace` automatically rolls back to `OldComp`.

---

## 3. Proof-Carrying Coeffect Witnesses (`cordis-lemmascript/witness`)

Section 5.1.1 (p. 59) of the Cordis paper notes that Cordis's TypeScript runtime leaves both formal witnesses unchecked:
- **Def 8 (Revertibility):** `observe(undoOp(applyOp(s, x), x), q) == observe(s, q)`
- **Def 46 (Commutativity up to `≃_k`):** distinct operations commute across forward/forward, forward/inverse, and inverse/inverse orders.

The optional Node subpath export `"cordis-lemmascript/witness"` checks both mechanically using LemmaScript (`lsc gen` + `lsc gen-check`), a zero-axiom static audit, and `dafny verify --verify-included-files`:

```ts
import { createWitnessGate } from "cordis-lemmascript/witness";

const gate = createWitnessGate();
const res = await ctx.replace(CurrentStore, CandidateStore, { gate });
// Only candidates whose TypeScript implementation + Dafny proof satisfy Def 8 & Def 46 commit!
```

Run both included examples directly on Node 24+:

```sh
npm run example:app      # Modular HTTP/auth pipeline (isolate, intercept, guard, replace + rollback)
npm run example:witness  # Paper p. 29 taxonomy verified live with LemmaScript + Dafny
```
