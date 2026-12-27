import assert from "node:assert/strict";
import test from "node:test";

import {
  Context,
  CordisError,
  EventEmitter,
  createCoeffect,
  createTaggedRegistry,
  defineComponent,
  type GuardDecision,
} from "../src/index.ts";

function deferred<T = void>() {
  let resolve!: (v: T | PromiseLike<T>) => void;
  let reject!: (e?: unknown) => void;
  const promise = new Promise<T>((res, rej) => {
    resolve = res;
    reject = rej;
  });
  return { promise, resolve, reject };
}

test("1. Reactive provide/inject activation, frozen deps, and Paper Alg 6 ctx.require()", async () => {
  interface Services {
    db: { name: string };
    cache: { hit: boolean };
  }
  const ctx = new Context<Services>();
  const events: string[] = [];

  // Mount consumer BEFORE provider -> stays `inactive`
  const consumer = ctx.use(
    defineComponent<Services, readonly ["db"]>({
      name: "consumer",
      inject: ["db"],
      apply(c, deps) {
        events.push(`consumer:up:${deps.db.name}`);
        assert.equal(c.require("db"), deps.db);
        // Accessing undeclared service throws UNDECLARED_ACCESS (Paper Alg 6)
        assert.throws(
          () => c.require("cache"),
          (err: unknown) => err instanceof CordisError && err.code === "UNDECLARED_ACCESS",
        );
        return () => {
          events.push(`consumer:down:${c.require("db").name}`);
        };
      },
    }),
  );

  await ctx.quiesce();
  assert.equal(consumer.state, "inactive");
  assert.deepEqual(consumer.snapshot, { state: "inactive", missing: ["db"] });
  assert.throws(
    () => consumer.ctx.require("db"),
    (err: unknown) => err instanceof CordisError && err.code === "INACTIVE_ACCESS",
  );
  await assert.rejects(
    () => consumer.ready(),
    (err: unknown) => err instanceof CordisError && err.code === "PENDING" && err.missing?.[0] === "db",
  );

  // Now mount provider -> consumer activates reactively!
  const provider = ctx.use(
    defineComponent<Services>({
      name: "db-provider",
      provides: ["db"],
      apply(c) {
        events.push("db:up");
        c.provide("db", { name: "pg" });
        return () => {
          events.push("db:down");
        };
      },
    }),
  );
  await ctx.quiesce();
  assert.equal(provider.state, "active");
  assert.equal(consumer.state, "active");
  assert.deepEqual(events, ["db:up", "consumer:up:pg"]);

  // Disposing provider unloads consumer BEFORE provider's own teardown (Paper Thm 70)
  await provider.dispose();
  assert.equal(provider.state, "disposed");
  assert.equal(consumer.state, "inactive");
  assert.deepEqual(events, ["db:up", "consumer:up:pg", "consumer:down:pg", "db:down"]);

  await ctx.dispose();
});

test("2. 3-fiber chain (P -> M -> C) dependent-before-provider teardown (Paper Thm 70)", async () => {
  interface Services {
    db: string;
    api: string;
  }
  const ctx = new Context<Services>();
  const order: string[] = [];
  const cGate = deferred();
  const mGate = deferred();

  const p = ctx.use(
    defineComponent<Services>({
      name: "P",
      provides: ["db"],
      apply(c) {
        c.provide("db", "db-val");
        order.push("P:up");
        return () => {
          order.push("P:down");
        };
      },
    }),
  );

  const m = ctx.use(
    defineComponent<Services, readonly ["db"]>({
      name: "M",
      inject: ["db"],
      provides: ["api"],
      apply(c, deps) {
        c.provide("api", `api(${deps.db})`);
        order.push("M:up");
        return async () => {
          assert.equal(c.require("db"), "db-val", "M must still read db during teardown");
          await mGate.promise;
          order.push("M:down");
        };
      },
    }),
  );

  const cFiber = ctx.use(
    defineComponent<Services, readonly ["api"]>({
      name: "C",
      inject: ["api"],
      apply(c, deps) {
        order.push(`C:up:${deps.api}`);
        return async () => {
          assert.equal(c.require("api"), "api(db-val)", "C must still read api during teardown");
          await cGate.promise;
          order.push("C:down");
        };
      },
    }),
  );

  await ctx.quiesce();
  assert.equal(cFiber.state, "active");

  // Begin disposing P -> M and C must enter unloading; P MUST wait for M, M MUST wait for C!
  const pDispose = p.dispose();
  await new Promise((r) => setTimeout(r, 15));
  assert.equal(p.state, "unloading");
  assert.equal(m.state, "unloading");
  assert.equal(cFiber.state, "unloading");

  // Release M first — M still CANNOT run its teardown until C finishes!
  mGate.resolve();
  await new Promise((r) => setTimeout(r, 15));
  assert.deepEqual(order, ["P:up", "M:up", "C:up:api(db-val)"]);

  // Release C -> C drains, then M drains, then P drains!
  cGate.resolve();
  await pDispose;
  assert.deepEqual(order, ["P:up", "M:up", "C:up:api(db-val)", "C:down", "M:down", "P:down"]);
  await ctx.dispose();
});

test("3. Isolation realms (Def 24-25), joined realms, and Cordis Issue #1 non-aliasing", async () => {
  interface Services {
    db: string;
    shared: string;
  }
  const ctx = new Context<Services>();
  ctx.provide("db", "root-db");
  ctx.provide("shared", "global-shared");

  // Separate anonymous realm
  const isoA = ctx.isolate("db");
  isoA.provide("db", "realm-A-db");

  // Joined realm via shared symbol
  const sharedSym = Symbol("tenant-B");
  const isoB1 = ctx.isolate("db", sharedSym);
  const isoB2 = ctx.isolate("db", sharedSym);
  isoB1.provide("db", "realm-B-db");

  const seen: Record<string, string> = {};
  ctx.inject(["db", "shared"], (_c, d) => {
    seen.root = `${d.db}+${d.shared}`;
  });
  isoA.inject(["db", "shared"], (_c, d) => {
    seen.a = `${d.db}+${d.shared}`;
  });
  isoB2.inject(["db", "shared"], (_c, d) => {
    seen.b = `${d.db}+${d.shared}`;
  });

  await ctx.quiesce();
  assert.deepEqual(seen, {
    root: "root-db+global-shared",
    a: "realm-A-db+global-shared",
    b: "realm-B-db+global-shared",
  });

  // Duplicate provision in SAME realm throws DUPLICATE_PROVISION
  assert.throws(
    () => isoB2.provide("db", "conflict"),
    (err: unknown) => err instanceof CordisError && err.code === "DUPLICATE_PROVISION",
  );
  // Original parent context was NOT mutated by isolate()
  assert.equal(ctx.get("db"), "root-db");
  await ctx.dispose();
});

test("4. Right-biased monoidal interception metadata (Def 26-27) without reloads", async () => {
  interface Services {
    fs: { check(c: Context<Services>): { root: string; readOnly: boolean } };
  }
  const ctx = new Context<Services>();
  let loads = 0;
  ctx.provide("fs", {
    check(c) {
      return c.resolveIntercept<{ root: string; readOnly: boolean }>("fs", (items) => {
        let root = "/";
        let readOnly = false;
        for (const it of items) {
          if (it.root !== undefined) root = it.root;
          if (it.readOnly !== undefined) readOnly = readOnly || it.readOnly; // monotone tightening
        }
        return { root, readOnly };
      });
    },
  });

  const restricted = ctx
    .intercept("fs", { root: "/workspace", readOnly: false })
    .intercept("fs", { readOnly: true });

  let observed!: { root: string; readOnly: boolean };
  restricted.inject(["fs"], (c, d) => {
    loads++;
    observed = d.fs.check(c);
  });
  await ctx.quiesce();
  assert.equal(loads, 1);
  assert.deepEqual(observed, { root: "/workspace", readOnly: true });
  await ctx.dispose();
});

test("5. Revertible effects: generators, LIFO order, #353 shared teardown, #421 barrier & sync-throw idempotency", async () => {
  const ctx = new Context();
  const log: string[] = [];

  // 5a. Sync generator effect iterator + partial-setup rollback on throw (Paper Def 17 & Thm 16)
  assert.throws(() => {
    ctx.effect(function* () {
      log.push("step1");
      yield () => {
        log.push("undo1");
      };
      log.push("step2");
      yield () => {
        log.push("undo2");
      };
      throw new Error("boom at step 3");
    });
  }, /boom at step 3/);
  await new Promise((r) => setTimeout(r, 10));
  assert.deepEqual(log, ["step1", "step2", "undo2", "undo1"]);

  // 5b. Async generator effect iterator + LIFO teardown
  const asyncLog: string[] = [];
  const asyncEff = ctx.effect(async function* () {
    asyncLog.push("a1");
    yield () => {
      asyncLog.push("u1");
    };
    await Promise.resolve();
    asyncLog.push("a2");
    yield () => {
      asyncLog.push("u2");
    };
  });
  await asyncEff.ready;
  assert.equal(asyncEff.disposed, false);
  await asyncEff();
  assert.equal(asyncEff.disposed, true);
  assert.deepEqual(asyncLog, ["a1", "a2", "u2", "u1"]);

  // 5c. Cordis PR #353 regression: manual dispose in progress -> fiber unload MUST wait for it!
  const teardownGate = deferred();
  let teardownRuns = 0;
  let manualDispose!: ReturnType<typeof ctx.effect>;
  const f353 = ctx.use((c) => {
    manualDispose = c.effect(() => async () => {
      teardownRuns++;
      await teardownGate.promise;
    });
  });
  await f353.settle();

  const manualP = manualDispose(); // enters `tearing_down`
  const unloadP = f353.dispose(); // MUST wait for `manualP` instead of finishing early!
  await new Promise((r) => setTimeout(r, 15));
  assert.equal(f353.state, "unloading", "Fiber MUST remain unloading while manual teardown is in flight (#353)");
  teardownGate.resolve();
  await Promise.all([manualP, unloadP]);
  assert.equal(teardownRuns, 1, "Teardown must execute exactly once");
  assert.equal(f353.state, "disposed");

  // 5d. Cordis PR #421 regression: effect setup synchronously triggers fiber dispose -> disposer still runs!
  let cleaned421 = false;
  const f421 = ctx.use((c) => {
    c.effect(() => {
      void c.fiber.dispose(); // triggers unload synchronously during setup!
      return () => {
        cleaned421 = true;
      };
    });
  });
  await f421.settle();
  assert.equal(cleaned421, true, "Disposer returned after sync self-dispose must still run (#421)");

  // 5e. Cordis Issue #2 regression: sync-throwing disposer stays idempotent across repeated dispose() calls!
  let syncThrowCalls = 0;
  const badEff = ctx.effect(() => () => {
    syncThrowCalls++;
    throw new Error("sync teardown failed");
  });
  await assert.rejects(() => badEff(), /sync teardown failed/);
  await assert.rejects(() => badEff(), /sync teardown failed/);
  assert.equal(syncThrowCalls, 1, "Sync-throwing disposer must NOT re-execute on second call");

  await ctx.dispose();
});

test("6. EventEmitter: emit, emitAsync, bail, bailAsync, cascade (dup-next guard), monotonic guard & auto-cleanup", async () => {
  const ctx = new Context();
  const bus = new EventEmitter<{
    ping(x: number): void;
    asyncPing(x: number): Promise<void>;
    find(x: number): string | undefined;
    findAsync(x: number): Promise<string | undefined>;
    wrap(x: string, next: () => string): string;
    policy(cmd: string): GuardDecision;
  }>({ scopeKey: "bus" });

  const f1 = ctx.use((c) => {
    bus.on(c, "find", (x) => (x > 10 ? "big" : undefined));
    bus.on(c, "findAsync", async (x) => (x === 7 ? "lucky" : undefined));
    bus.on(c, "wrap", (x, next) => `[outer:${next()}]`);
    bus.on(c, "policy", (cmd) => (cmd.startsWith("rm") ? { allow: false, reason: "no rm" } : { allow: true }));
  });
  const f2 = ctx.use((c) => {
    bus.on(c, "wrap", (x, next) => `<inner:${x}:${next()}>`);
    // Later listener returns allow: true -> MUST NOT override earlier denial!
    bus.on(c, "policy", () => ({ allow: true }));
  });
  await ctx.quiesce();

  assert.equal(bus.bail("find", 5), undefined);
  assert.equal(bus.bail("find", 20), "big");
  assert.equal(await bus.bailAsync("findAsync", 7), "lucky");
  assert.equal(bus.cascade("wrap", "hi", () => "core"), "[outer:<inner:hi:core>]");

  // Monotonic deny-only guard
  const denied = await bus.guard("policy", "rm -rf /");
  assert.equal(denied.allow, false);
  if (!denied.allow) assert.equal(denied.reason, "no rm");
  const allowed = await bus.guard("policy", "ls");
  assert.equal(allowed.allow, true);

  // Duplicate `next()` inside cascade throws immediately
  const dupFiber = ctx.use((c) => {
    bus.on(c, "wrap", (_x, next) => {
      next();
      return next();
    });
  });
  await dupFiber.settle();
  assert.throws(() => bus.cascade("wrap", "x", () => "core"), /next\(\) called multiple times/);
  await dupFiber.dispose();

  // Realm isolation on EventEmitter
  const iso = ctx.isolate("bus");
  let isoHits = 0;
  bus.on(iso, "ping", () => {
    isoHits++;
  });
  bus.emitIn(ctx, "ping", 1);
  assert.equal(isoHits, 0);
  bus.emitIn(iso, "ping", 1);
  assert.equal(isoHits, 1);

  // Disposing f1 & f2 removes all their listeners automatically!
  await f1.dispose();
  await f2.dispose();
  assert.equal(bus.listenerCount("wrap"), 0);
  assert.equal(bus.listenerCount("policy"), 0);
  await ctx.dispose();
});

test("7. RCU task pinning (`fiber.task`) and `fiber.signal` abort on unload", async () => {
  const ctx = new Context();
  const taskGate = deferred<string>();
  let signalAborted = false;

  const f = ctx.use((c) => {
    c.fiber.signal.addEventListener("abort", () => {
      signalAborted = true;
    });
  });
  await f.settle();

  const runningTask = f.task(() => taskGate.promise);
  const disposeP = f.dispose();
  await new Promise((r) => setTimeout(r, 15));

  assert.equal(signalAborted, true, "fiber.signal must abort as soon as unload starts");
  assert.equal(f.state, "unloading", "Fiber must stay unloading while pinned task is in flight");

  taskGate.resolve("done-ok");
  assert.equal(await runningTask, "done-ok");
  await disposeP;
  assert.equal(f.state, "disposed");
  await ctx.dispose();
});

test("8. Concurrent `fiber.update()` superseding, in-place `onUpdate`, restart, and failed recovery", async () => {
  const ctx = new Context();
  const v1Gate = deferred<number>();
  const v2Gate = deferred<number>();
  const applied: number[] = [];

  const comp = defineComponent<{}, readonly [], number, number>({
    name: "configurable",
    validate: async (raw) => {
      const n = Number(raw);
      if (n < 0) throw new Error("negative config");
      if (n === 10) return v1Gate.promise;
      if (n === 20) return v2Gate.promise;
      return n;
    },
    apply(c, _deps, cfg) {
      applied.push(cfg);
      c.fiber.onUpdate((nextCfg: number, next) => {
        if (nextCfg === 20) {
          applied.push(nextCfg); // applied in-place without restart!
          return;
        }
        return next(); // fall back to restart for other values
      });
      return { value: cfg };
    },
  });

  const f = ctx.use(comp, 1);
  assert.equal(await f.ready(), 1);

  // Fire two concurrent updates: 10 (slow) and 20 (resolves first -> supersedes 10!)
  const u1 = f.update(10);
  const u2 = f.update(20);
  v2Gate.resolve(20);
  await u2;
  await assert.rejects(
    () => u1,
    (err: unknown) => err instanceof CordisError && err.code === "UPDATE_SUPERSEDED",
  );
  v1Gate.resolve(10);
  await f.settle();
  assert.deepEqual(applied, [1, 20]);

  // Trigger restart via `next()` in onUpdate
  await f.update(30);
  await f.settle();
  assert.deepEqual(applied, [1, 20, 30]);
  assert.equal(await f.ready(), 30);

  // Invalid config fails update without breaking active fiber
  await assert.rejects(() => f.update(-5), /negative config/);
  assert.equal(f.state, "active");

  await ctx.dispose();
});

test("9. Structured coeffect (Def 29) & verified TaggedRegistry: out-of-order recovery (Thm 68) & confluence (Thm 80)", async () => {
  const ctx = new Context();

  // Custom Paper Def 29 coeffect: key-value map with fresh-tag entries
  const kv = createCoeffect({
    key: "kv",
    init: () => new Map<number, string>(),
    ops: {
      put: (state, item: { tag: number; val: string }) => {
        const next = new Map(state);
        next.set(item.tag, item.val);
        return {
          state: next,
          undo: (cur) => {
            const m = new Map(cur);
            m.delete(item.tag);
            return m;
          },
          outcome: item.tag,
        };
      },
    },
  });

  const reg = createTaggedRegistry<string>("routes");

  const fA = ctx.use((c) => {
    kv.perform(c, "put", { tag: 1, val: "A" });
    reg.register(c, "/a");
  });
  const fB = ctx.use((c) => {
    kv.perform(c, "put", { tag: 2, val: "B" });
    reg.register(c, "/b");
  });
  const fC = ctx.use((c) => {
    kv.perform(c, "put", { tag: 3, val: "C" });
    reg.register(c, "/c");
  });
  await ctx.quiesce();
  assert.deepEqual(reg.values(), ["/a", "/b", "/c"]);
  assert.equal(kv.getState().size, 3);

  // Unload middle fiber B out-of-order: A and C remain completely intact (Paper Thm 68)!
  await fB.dispose();
  assert.deepEqual(reg.values(), ["/a", "/c"]);
  assert.deepEqual([...kv.getState().entries()], [[1, "A"], [3, "C"]]);

  // Unload A then C -> recovers exact empty state (Paper Cor 69 & Thm 80)!
  await fA.dispose();
  await fC.dispose();
  assert.deepEqual(reg.values(), []);
  assert.equal(kv.getState().size, 0);
  await ctx.dispose();
});

test("10. Transactional `ctx.replace()` gate rejection, rollback on failure, and Paper §6.5 cycle detection", async () => {
  interface Services {
    a: string;
    b: string;
  }
  const ctx = new Context<Services>();

  // 10a. Cycle detection (Paper §6.5)
  const compA = defineComponent<Services, readonly ["b"]>({
    name: "A",
    inject: ["b"],
    provides: ["a"],
    apply(c) {
      c.provide("a", "a-val");
    },
  });
  const compB = defineComponent<Services, readonly ["a"]>({
    name: "B",
    inject: ["a"],
    provides: ["b"],
    apply(c) {
      c.provide("b", "b-val");
    },
  });
  const fa = ctx.use(compA);
  const fb = ctx.use(compB);
  await ctx.quiesce();
  assert.equal(fa.state, "inactive");
  assert.equal(fb.state, "inactive");
  const cycle = ctx.checkCycles();
  assert.ok(cycle && cycle.length >= 3 && cycle[0] === cycle[cycle.length - 1], `Expected cycle, got ${cycle}`);
  await fa.dispose();
  await fb.dispose();
  assert.equal(ctx.checkCycles(), null);

  // 10b. Gate rejection & automatic rollback in `ctx.replace()`
  const v1 = defineComponent<Services>({
    name: "a-v1",
    provides: ["a"],
    apply(c) {
      c.provide("a", "v1");
    },
  });
  const vBad = defineComponent<Services>({
    name: "a-bad",
    provides: ["a"],
    apply() {
      throw new Error("init crashed");
    },
  });
  const v2 = defineComponent<Services>({
    name: "a-v2",
    provides: ["a"],
    apply(c) {
      c.provide("a", "v2");
    },
  });

  ctx.use(v1);
  await ctx.quiesce();
  assert.equal(ctx.get("a"), "v1");

  const gateRej = await ctx.replace(v1, v2, {
    gate: () => ({ ok: false, reason: "policy rejected" }),
  });
  assert.equal(gateRej.ok, false);
  assert.equal(gateRej.stage, "rejected_gate");
  assert.equal(ctx.get("a"), "v1");

  const rolled = await ctx.replace(v1, vBad);
  assert.equal(rolled.ok, false);
  assert.equal(rolled.stage, "rolled_back");
  assert.equal(ctx.get("a"), "v1");

  const ok = await ctx.replace(v1, v2);
  assert.equal(ok.ok, true);
  assert.equal(ok.stage, "committed");
  assert.equal(ctx.get("a"), "v2");

  await ctx.dispose();
});

test("11. Compiled `dist/index.js` plain Node ESM export smoke test", async () => {
  const distUrl = new URL("../dist/index.js", import.meta.url).href;
  const dist = (await import(distUrl)) as typeof import("../src/index.ts");
  const ctx = new dist.Context<{ hello: string }>();
  ctx.provide("hello", "world");
  let seen = "";
  ctx.inject(["hello"], (_c, d) => {
    seen = d.hello;
  });
  await ctx.quiesce();
  assert.equal(seen, "world");
  await ctx.dispose();
});

test("12. Lifecycle regressions: stale initial validation, cross-version update, disposal on activation, rebind during withdrawal", async () => {
  // 12a. Stale initial validation must NOT authorize a replacement component
  {
    const ctx = new Context();
    const v1ValidateGate = deferred<string>();
    const v2SeenConfigs: unknown[] = [];

    const V1 = defineComponent<{}, readonly [], string>({
      name: "V1",
      validate: () => v1ValidateGate.promise,
      apply() {},
    });
    const V2 = defineComponent<{}, readonly [], string>({
      name: "V2",
      validate: (raw) => {
        if (raw === "bad-for-v2") throw new Error("v2 rejected config");
        return `v2:${String(raw)}`;
      },
      apply(_c, _d, cfg) {
        v2SeenConfigs.push(cfg);
      },
    });

    const f = ctx.use(V1, "bad-for-v2");
    await Promise.resolve(); // V1 is now awaiting v1ValidateGate
    const replaceP = ctx.replace(V1, V2, { rollbackOnFailure: false });
    v1ValidateGate.resolve("stale-v1-validated"); // resolves AFTER replace bumped epoch!
    await replaceP;

    assert.equal(f.state, "failed", "V2 must run its own validator and reject bad-for-v2");
    assert.deepEqual(v2SeenConfigs, [], "V2 must never execute with V1's stale validated config");
    await ctx.dispose();
  }

  // 12b. Pending configuration updates from V1 must NOT cross onto replacement V2
  {
    const ctx = new Context();
    const v1UpdateGate = deferred<string>();
    const v2Updates: unknown[] = [];

    const V1 = defineComponent<{}, readonly [], string>({
      name: "V1",
      validate: (raw) => (raw === "slow-v1-update" ? v1UpdateGate.promise : String(raw)),
      apply() {},
    });
    const V2 = defineComponent<{}, readonly [], string>({
      name: "V2",
      validate: (raw) => `v2:${String(raw)}`,
      apply(c, _d, cfg) {
        v2Updates.push(cfg);
        c.fiber.onUpdate((next) => {
          v2Updates.push(`onUpdate:${String(next)}`);
        });
      },
    });

    const f = ctx.use(V1, "init");
    await f.settle();
    const pendingUpd = f.update("slow-v1-update");
    const rep = await ctx.replace(V1, V2);
    assert.equal(rep.ok, true);
    await assert.rejects(
      () => pendingUpd,
      (err: unknown) => err instanceof CordisError && err.code === "UPDATE_SUPERSEDED",
    );
    v1UpdateGate.resolve("leaked-from-v1");
    await new Promise((r) => setTimeout(r, 10));
    await ctx.quiesce();
    assert.deepEqual(v2Updates, ["v2:init"], "V1's pending update must never reach V2");
    await ctx.dispose();
  }

  // 12c. Synchronous disposal inside an activation callback must NOT leave a disposed provider active
  {
    interface S {
      svc: string;
    }
    const ctx = new Context<S>();
    let disposedDuringActivation = false;

    const Provider = defineComponent<S>({
      name: "ephemeral-provider",
      provides: ["svc"],
      apply(c) {
        c.provide("svc", "live");
      },
    });

    let pFiber!: ReturnType<typeof ctx.use>;
    ctx.events.on(ctx, "status", (fiber, _prev, next) => {
      if (fiber === pFiber && next === "active" && !disposedDuringActivation) {
        disposedDuringActivation = true;
        void pFiber.dispose();
      }
    });

    pFiber = ctx.use(Provider);
    await ctx.quiesce();
    assert.equal(disposedDuringActivation, true);
    assert.equal(pFiber.isDisposed, true);
    assert.equal(pFiber.state, "disposed", "Provider disposed during activation callback must NOT stay active");
    assert.equal(ctx.get("svc"), undefined, "Disposed provider's binding must be withdrawn");
    await ctx.dispose();
  }

  // 12d. Attempting to rebind a service while prior binding is withdrawing must NOT strand teardown
  {
    interface S {
      db: string;
    }
    const ctx = new Context<S>();
    const consumerDrainGate = deferred();

    const withdrawDb1 = ctx.provide("db", "db1");
    const cFiber = ctx.inject(["db"], () => async () => {
      await consumerDrainGate.promise;
    });
    await ctx.quiesce();
    assert.equal(cFiber.state, "active");

    // Start withdrawing db1 while consumer is still draining
    const withdrawP = withdrawDb1();
    await new Promise((r) => setTimeout(r, 10));
    assert.equal(cFiber.state, "unloading");

    // Rebinding "db" before db1 finishes withdrawing must be rejected (reserving slot)
    assert.throws(
      () => ctx.provide("db", "db2"),
      (err: unknown) => err instanceof CordisError && err.code === "DUPLICATE_PROVISION",
    );

    // Releasing consumer drain must allow withdrawP to complete promptly (never stranded!)
    consumerDrainGate.resolve();
    await withdrawP;
    assert.equal(ctx.get("db"), undefined);

    // After withdrawal completes, rebinding succeeds cleanly
    ctx.provide("db", "db2");
    await ctx.quiesce();
    assert.equal(ctx.get("db"), "db2");
    assert.equal(cFiber.state, "active");
    await ctx.dispose();
  }
});
