/**
 * Live Model-Based Testing (`runQuintMBT`) driving the REAL `Context` / `Fiber` runtime
 * directly from adversarial Quint traces of `specs/spatiotemporal.qnt` — zero state repair
 * and ZERO driver shadow booleans!
 *
 * Every projected field in `getState()` is observed strictly from the live runtime
 * (`ctx.inspectKernel()`, `fiber.isDisposed`, and `disposeFn.disposed`), verifying:
 *   - 3-fiber chain (P1 -> M2 -> C3) in Realm 0 + isolated provider P4 in Realm 1
 *   - Dependent-before-provider unload ordering (Paper Thm 70)
 *   - Live `ctx.require(...)` checks during dependent teardown (Paper Alg 6)
 *   - Async effect teardown waiting (#353) & RCU task pinning (`fiber.task`)
 *   - Realm non-aliasing (Paper Def 24-25 / Cordis Issue #1)
 */

import assert from "node:assert/strict";
import { dirname, join } from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";

import { runQuintMBT } from "../../lemmascript-quint/dist/connect.js";
import { Context, defineComponent, type AsyncDisposable, type Fiber } from "../src/index.ts";
import { isInstalledPhase } from "../src/kernel.ts";

const __dirname = dirname(fileURLToPath(import.meta.url));
const SPEC_PATH = join(__dirname, "../specs/spatiotemporal.qnt");

interface MbtServices {
  db: string;
  api: string;
}

/**
 * State projected independently from Quint (`extractSpecState`) and from the real
 * runtime (`ctx.inspectKernel()` + `fiber.isDisposed` + `disposeFn.disposed`).
 */
interface ProjectedState {
  /** Unretired fiber IDs currently live in the kernel registry. */
  liveUnretiredFids: number[];
  /** Retired fibers (still tracked until `removeFiber`) observed from `fiber.isDisposed`. */
  retiredFids: number[];
  /** In-flight pinned task counts observed directly from `ctx.inspectKernel().fibers`. */
  activeTasks: Record<string, number>;
  /** Non-disposed effect IDs observed directly from `ctx.inspectKernel().effects`. */
  pendingEffectIds: number[];
  /** Disposed effect IDs observed directly from `disposeFn.disposed` and absence from `k.effects`. */
  disposedEffectIds: number[];
  /** All runtime kernel invariants hold at this step. */
  invariantsOk: boolean;
}

function makeGate() {
  let resolve!: () => void;
  let settled = false;
  const promise = new Promise<void>((res) => {
    resolve = () => {
      if (!settled) {
        settled = true;
        res();
      }
    };
  });
  return { promise, resolve, isSettled: () => settled };
}

function waitOrAbort(gate: ReturnType<typeof makeGate>, signal: AbortSignal): Promise<void> {
  if (gate.isSettled() || signal.aborted) return Promise.resolve();
  return new Promise<void>((resolve) => {
    const done = () => {
      signal.removeEventListener("abort", done);
      resolve();
    };
    signal.addEventListener("abort", done, { once: true });
    void gate.promise.then(done);
  });
}

interface FiberSlot {
  readonly fid: number;
  readonly fiber: Fiber<MbtServices, unknown>;
  readonly provideGate: ReturnType<typeof makeGate>;
  readonly finishGate: ReturnType<typeof makeGate>;
  taskGate?: ReturnType<typeof makeGate>;
  taskPromise?: Promise<void>;
  disposePromise?: Promise<void>;
}

interface EffectSlot {
  readonly eid: number;
  readonly realEffectId: number;
  readonly fid: number;
  readonly disposeFn: AsyncDisposable;
  readonly teardownGate: ReturnType<typeof makeGate>;
  teardownPromise?: Promise<void>;
}

async function flushMicrotasks(n = 8) {
  for (let i = 0; i < n; i++) await Promise.resolve();
}

function extractSpecState(s: Record<string, unknown>): ProjectedState {
  const rawFibers = (s.fibers as Array<Record<string, unknown>>) ?? [];
  const rawEffects = (s.effects as Array<Record<string, unknown>>) ?? [];

  const liveUnretiredFids = rawFibers
    .filter((f) => Number(f.id) > 0 && !Boolean(f.retired))
    .map((f) => Number(f.id))
    .sort((a, b) => a - b);

  const retiredFids = rawFibers
    .filter((f) => Number(f.id) > 0 && Boolean(f.retired))
    .map((f) => Number(f.id))
    .sort((a, b) => a - b);

  const activeTasks: Record<string, number> = {};
  for (const f of rawFibers) {
    const id = Number(f.id);
    const t = Number(f.activeTasks);
    if (id > 0 && t > 0) activeTasks[String(id)] = t;
  }

  const pendingEffectIds = rawEffects
    .filter((e) => String(e.phase) !== "disposed")
    .map((e) => Number(e.id))
    .sort((a, b) => a - b);

  const disposedEffectIds = rawEffects
    .filter((e) => String(e.phase) === "disposed")
    .map((e) => Number(e.id))
    .sort((a, b) => a - b);

  return {
    liveUnretiredFids,
    retiredFids,
    activeTasks,
    pendingEffectIds,
    disposedEffectIds,
    invariantsOk: true,
  };
}

test("Live Quint MBT: 60 adversarial traces of specs/spatiotemporal.qnt against real Context/Fiber runtime", async () => {
  let liveRequireChecks = 0;
  let effectTeardownsExercised = 0;
  let tasksExercised = 0;
  const activeContexts: Array<() => Promise<void>> = [];

  const report = await runQuintMBT<ProjectedState>({
    spec: SPEC_PATH,
    main: "spatiotemporal",
    nTraces: 60,
    maxSteps: 28,
    seed: "0xc0de15",
    decode: { bigint: "number", sets: "array", maps: "object" },
    extractSpecState,
    createDriver() {
      const ctx = new Context<MbtServices>();
      const isoRealm1 = ctx.isolate("db");
      // Pure ID/handle correlation maps (zero shadow status booleans!)
      const slots = new Map<number, FiberSlot>();
      const realFiberIdToFid = new Map<number, number>();
      const effects = new Map<number, EffectSlot>();
      const realEffectIdToEid = new Map<number, number>();
      let nextEffectId = 1;

      activeContexts.push(async () => {
        for (const ef of effects.values()) ef.teardownGate.resolve();
        for (const sl of slots.values()) {
          sl.provideGate.resolve();
          sl.finishGate.resolve();
          sl.taskGate?.resolve();
        }
        await ctx.dispose();
      });

      function checkRealRuntimeInvariants(): boolean {
        const k = ctx.inspectKernel();
        const byId = new Map(k.fibers.map((f) => [f.id, f]));

        // 1. WellFormed + DependentBeforeProvider + RealmIsolation + live Alg 6 require()
        for (const f of k.fibers) {
          if (isInstalledPhase(f.phase)) {
            for (const v of f.committed) {
              const prov = byId.get(v.providerId);
              assert.ok(prov, `Committed provider #${v.providerId} must exist in real runtime`);
              assert.ok(
                isInstalledPhase(prov.phase),
                `Paper Thm 70: provider #${v.providerId} (${prov.phase}) must stay installed while consumer #${f.id} is ${f.phase}`,
              );
              const m2Slot = slots.get(2);
              const p4Slot = slots.get(4);
              if (m2Slot && p4Slot && f.id === m2Slot.fiber.id) {
                assert.notEqual(v.providerId, p4Slot.fiber.id, "Realm 0 M2 must never bind to Realm 1 P4");
              }
              const fid = realFiberIdToFid.get(f.id);
              const slot = fid !== undefined ? slots.get(fid) : undefined;
              if (slot && (v.key === "db" || v.key === "api")) {
                const val = slot.fiber.ctx.require(v.key);
                assert.equal(typeof val, "string");
                if (slot.fid === 2 && v.key === "db") assert.equal(val, "db-realm-0");
                liveRequireChecks++;
              }
            }
          }
        }

        // 2. RCU Task Pinning observed directly from `k.fibers`: activeTasks > 0 implies installed
        for (const f of k.fibers) {
          if (f.activeTasks > 0) {
            assert.ok(isInstalledPhase(f.phase), `Task-pinned fiber #${f.id} left installed (${f.phase})`);
          }
        }

        // 3. #353 Effect Teardown Waiting observed directly from `k.effects`
        for (const e of k.effects) {
          if (e.phase === "tearing_down") {
            const owner = byId.get(e.fiberId);
            if (owner) {
              assert.notEqual(
                owner.phase,
                "disposed",
                `#353: fiber #${e.fiberId} reached disposed while effect #${e.id} was tearing_down`,
              );
            }
          }
        }
        return true;
      }

      return {
        async step(action: string, picks: Record<string, unknown>) {
          const fid = Number(picks.fid ?? 0);
          const eid = Number(picks.eid ?? 0);

          switch (action) {
            case "insertFiber": {
              const provideGate = makeGate();
              const finishGate = makeGate();
              let fiber: Fiber<MbtServices, unknown>;

              if (fid === 1) {
                fiber = ctx.use(
                  defineComponent<MbtServices>({
                    name: "P1",
                    provides: ["db"],
                    async apply(c) {
                      await waitOrAbort(provideGate, c.fiber.signal);
                      if (!c.fiber.isLive || c.fiber.signal.aborted) return;
                      c.provide("db", "db-realm-0");
                      await waitOrAbort(finishGate, c.fiber.signal);
                    },
                  }),
                );
              } else if (fid === 2) {
                fiber = ctx.use(
                  defineComponent<MbtServices, readonly ["db"]>({
                    name: "M2",
                    inject: ["db"],
                    provides: ["api"],
                    async apply(c, deps) {
                      assert.equal(deps.db, "db-realm-0");
                      await waitOrAbort(provideGate, c.fiber.signal);
                      if (!c.fiber.isLive || c.fiber.signal.aborted) return;
                      c.provide("api", `api(${deps.db})`);
                      await waitOrAbort(finishGate, c.fiber.signal);
                    },
                  }),
                );
              } else if (fid === 3) {
                fiber = ctx.use(
                  defineComponent<MbtServices, readonly ["api"]>({
                    name: "C3",
                    inject: ["api"],
                    async apply(c, deps) {
                      assert.equal(deps.api, "api(db-realm-0)");
                      await waitOrAbort(finishGate, c.fiber.signal);
                    },
                  }),
                );
              } else {
                fiber = isoRealm1.use(
                  defineComponent<MbtServices>({
                    name: "P4",
                    provides: ["db"],
                    async apply(c) {
                      await waitOrAbort(provideGate, c.fiber.signal);
                      if (!c.fiber.isLive || c.fiber.signal.aborted) return;
                      c.provide("db", "db-realm-1");
                      await waitOrAbort(finishGate, c.fiber.signal);
                    },
                  }),
                );
              }

              slots.set(fid, { fid, fiber, provideGate, finishGate });
              realFiberIdToFid.set(fiber.id, fid);
              await flushMicrotasks();
              break;
            }

            case "provideDuringLoad": {
              const sl = slots.get(fid);
              if (sl) {
                sl.provideGate.resolve();
                await flushMicrotasks();
              }
              break;
            }

            case "finishLoad":
            case "divertLoad": {
              const sl = slots.get(fid);
              if (sl) {
                sl.provideGate.resolve();
                sl.finishGate.resolve();
                await flushMicrotasks();
              }
              break;
            }

            case "retireFiber": {
              const sl = slots.get(fid);
              if (sl) {
                sl.provideGate.resolve();
                sl.finishGate.resolve();
                sl.disposePromise = sl.fiber.dispose();
                await flushMicrotasks();
              }
              break;
            }

            case "removeFiber": {
              const sl = slots.get(fid);
              if (sl?.disposePromise) await sl.disposePromise;
              if (sl) realFiberIdToFid.delete(sl.fiber.id);
              slots.delete(fid);
              await flushMicrotasks();
              break;
            }

            case "startTask": {
              const sl = slots.get(fid);
              if (sl && sl.fiber.isLive) {
                const tg = makeGate();
                sl.taskGate = tg;
                sl.taskPromise = sl.fiber.task(() => tg.promise);
                tasksExercised++;
                await flushMicrotasks();
              }
              break;
            }

            case "finishTask": {
              const sl = slots.get(fid);
              if (sl?.taskGate) {
                sl.taskGate.resolve();
                await sl.taskPromise;
                sl.taskGate = undefined;
                sl.taskPromise = undefined;
                await flushMicrotasks();
              }
              break;
            }

            case "registerEffect": {
              const sl = slots.get(fid);
              const myEid = nextEffectId++;
              if (sl && sl.fiber.isLive) {
                const tg = makeGate();
                const disposeFn = sl.fiber.ctx.effect(() => async () => {
                  await tg.promise;
                }, `mbt-eff-${myEid}`);
                // Capture the real kernel EffectRecord.id created by `ctx.effect`
                const kEffs = ctx.inspectKernel().effects;
                const realEffectId = kEffs[kEffs.length - 1].id;
                effects.set(myEid, {
                  eid: myEid,
                  realEffectId,
                  fid,
                  disposeFn,
                  teardownGate: tg,
                });
                realEffectIdToEid.set(realEffectId, myEid);
                await flushMicrotasks();
              }
              break;
            }

            case "startEffectTeardown": {
              const ef = effects.get(eid);
              if (ef) {
                ef.teardownPromise = ef.disposeFn();
                effectTeardownsExercised++;
                await flushMicrotasks();
              }
              break;
            }

            case "completeEffectTeardown": {
              const ef = effects.get(eid);
              if (ef) {
                ef.teardownGate.resolve();
                if (ef.teardownPromise) await ef.teardownPromise;
                await flushMicrotasks();
              }
              break;
            }

            case "completeUnload": {
              const sl = slots.get(fid);
              if (sl?.fiber.isDisposed && sl.disposePromise) {
                await sl.disposePromise;
                assert.equal(sl.fiber.state, "disposed");
              }
              await flushMicrotasks();
              break;
            }

            case "beginLoad":
            case "leaveActive":
            default:
              await flushMicrotasks();
              break;
          }
        },

        /** Observed strictly from the real `Context` kernel & `Fiber`/`AsyncDisposable` objects. */
        getState(): ProjectedState {
          const invariantsOk = checkRealRuntimeInvariants();
          const k = ctx.inspectKernel();

          // Live unretired fibers read directly from `ctx.inspectKernel().fibers`
          const liveUnretiredFids = k.fibers
            .filter((f) => f.id > 0 && !f.retired && realFiberIdToFid.has(f.id))
            .map((f) => realFiberIdToFid.get(f.id)!)
            .sort((a, b) => a - b);

          // Retired fibers read directly from `fiber.isDisposed` (may already be GC'd from `k.fibers`)
          const retiredFids = [...slots.values()]
            .filter((sl) => sl.fiber.isDisposed)
            .map((sl) => sl.fid)
            .sort((a, b) => a - b);

          // Active tasks read directly from `ctx.inspectKernel().fibers`
          const activeTasks: Record<string, number> = {};
          for (const f of k.fibers) {
            const fid = realFiberIdToFid.get(f.id);
            if (fid !== undefined && f.activeTasks > 0) {
              activeTasks[String(fid)] = f.activeTasks;
            }
          }

          // Pending vs. disposed effects read directly from `ctx.inspectKernel().effects` & `disposeFn.disposed`
          const liveKernelEffectIds = new Set(k.effects.map((e) => e.id));
          const pendingEffectIds: number[] = [];
          const disposedEffectIds: number[] = [];
          for (const ef of effects.values()) {
            if (liveKernelEffectIds.has(ef.realEffectId)) {
              pendingEffectIds.push(ef.eid);
            } else {
              assert.equal(ef.disposeFn.disposed, true, `Settled effect #${ef.eid} must report disposed=true`);
              disposedEffectIds.push(ef.eid);
            }
          }
          pendingEffectIds.sort((a, b) => a - b);
          disposedEffectIds.sort((a, b) => a - b);

          return {
            liveUnretiredFids,
            retiredFids,
            activeTasks,
            pendingEffectIds,
            disposedEffectIds,
            invariantsOk,
          };
        },
      };
    },
  });

  for (const cleanup of activeContexts) await cleanup();

  console.log(
    `  ✓ Live MBT passed: ${report.tracesReplayed} traces, ${report.totalSteps} steps, ${liveRequireChecks} live Alg-6 require() checks, ${effectTeardownsExercised} async #353 teardowns, ${tasksExercised} pinned tasks`,
  );
  assert.equal(report.tracesReplayed, 60);
  assert.ok(report.totalSteps >= 500, `Expected >= 500 MBT steps, got ${report.totalSteps}`);
  assert.ok(liveRequireChecks > 0, "Expected live Alg-6 require() probes");
});
