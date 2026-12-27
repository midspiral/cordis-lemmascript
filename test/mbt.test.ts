/**
 * Live Model-Based Testing (`runQuintMBT`) driving the REAL `Context` / `Fiber` runtime
 * directly from adversarial Quint traces of `specs/spatiotemporal.qnt` — zero state repair!
 *
 * Verifies live conformance of:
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

interface ProjectedState {
  presentFids: number[];
  retiredFids: number[];
  activeTasks: Record<string, number>;
  effectPhases: Record<string, string>;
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
  fid: number;
  fiber: Fiber<MbtServices, unknown>;
  provideGate: ReturnType<typeof makeGate>;
  finishGate: ReturnType<typeof makeGate>;
  taskGate?: ReturnType<typeof makeGate>;
  taskPromise?: Promise<void>;
  disposePromise?: Promise<void>;
  retiredFlag: boolean;
}

interface EffectSlot {
  eid: number;
  fid: number;
  disposeFn: AsyncDisposable;
  teardownGate: ReturnType<typeof makeGate>;
  teardownPromise?: Promise<void>;
  phase: "armed" | "tearing_down" | "disposed";
}

async function flushMicrotasks(n = 8) {
  for (let i = 0; i < n; i++) await Promise.resolve();
}

function extractSpecState(s: Record<string, unknown>): ProjectedState {
  const rawFibers = (s.fibers as Array<Record<string, unknown>>) ?? [];
  const rawEffects = (s.effects as Array<Record<string, unknown>>) ?? [];

  const presentFids = rawFibers
    .map((f) => Number(f.id))
    .filter((id) => id > 0)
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

  const effectPhases: Record<string, string> = {};
  for (const e of rawEffects) {
    effectPhases[String(Number(e.id))] = String(e.phase);
  }

  return {
    presentFids,
    retiredFids,
    activeTasks,
    effectPhases,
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
      const slots = new Map<number, FiberSlot>();
      const effects = new Map<number, EffectSlot>();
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
              const slot = [...slots.values()].find((sl) => sl.fiber.id === f.id);
              if (slot && (v.key === "db" || v.key === "api")) {
                const val = slot.fiber.ctx.require(v.key);
                assert.equal(typeof val, "string");
                if (slot.fid === 2 && v.key === "db") assert.equal(val, "db-realm-0");
                liveRequireChecks++;
              }
            }
          }
        }

        // 2. RCU Task Pinning: open task prevents fiber from leaving installed
        for (const sl of slots.values()) {
          if (sl.taskGate && !sl.taskGate.isSettled()) {
            assert.ok(isInstalledPhase(sl.fiber.state), `Task-pinned fiber #${sl.fid} left installed (${sl.fiber.state})`);
          }
        }

        // 3. #353 Effect Teardown Waiting: tearing_down effect prevents fiber from reaching disposed
        for (const ef of effects.values()) {
          if (ef.phase === "tearing_down") {
            const sl = slots.get(ef.fid);
            if (sl && sl.disposePromise) {
              assert.notEqual(
                sl.fiber.state,
                "disposed",
                `#353: fiber #${ef.fid} reached disposed while effect #${ef.eid} was tearing_down`,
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

              slots.set(fid, { fid, fiber, provideGate, finishGate, retiredFlag: false });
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

            case "finishLoad": {
              const sl = slots.get(fid);
              if (sl) {
                sl.provideGate.resolve();
                sl.finishGate.resolve();
                await flushMicrotasks();
              }
              break;
            }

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
                sl.retiredFlag = true;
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
                effects.set(myEid, {
                  eid: myEid,
                  fid,
                  disposeFn,
                  teardownGate: tg,
                  phase: "armed",
                });
                await flushMicrotasks();
              }
              break;
            }

            case "startEffectTeardown": {
              const ef = effects.get(eid);
              if (ef && ef.phase === "armed") {
                ef.phase = "tearing_down";
                ef.teardownPromise = ef.disposeFn();
                effectTeardownsExercised++;
                await flushMicrotasks();
              }
              break;
            }

            case "completeEffectTeardown": {
              const ef = effects.get(eid);
              if (ef && ef.phase === "tearing_down") {
                ef.teardownGate.resolve();
                if (ef.teardownPromise) await ef.teardownPromise;
                ef.phase = "disposed";
                await flushMicrotasks();
              }
              break;
            }

            case "completeUnload": {
              const sl = slots.get(fid);
              if (sl?.retiredFlag && sl.disposePromise) {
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

        getState(): ProjectedState {
          const invariantsOk = checkRealRuntimeInvariants();
          const presentFids = [...slots.keys()].sort((a, b) => a - b);
          const retiredFids = [...slots.values()]
            .filter((s) => s.retiredFlag)
            .map((s) => s.fid)
            .sort((a, b) => a - b);
          const activeTasks: Record<string, number> = {};
          for (const sl of slots.values()) {
            const count = sl.fiber._getRecord().activeTasks;
            if (count > 0) activeTasks[String(sl.fid)] = count;
          }
          const effectPhases: Record<string, string> = {};
          for (const ef of effects.values()) {
            effectPhases[String(ef.eid)] = ef.phase;
          }
          return { presentFids, retiredFids, activeTasks, effectPhases, invariantsOk };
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
