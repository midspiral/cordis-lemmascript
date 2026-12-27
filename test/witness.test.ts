import assert from "node:assert/strict";
import test from "node:test";

import { runPluginAppDemo } from "../examples/plugin-app.ts";
import {
  AXIOM_SMUGGLER_CANDIDATE,
  BARE_SET_CANDIDATE,
  BROKEN_INVERSE_CANDIDATE,
  ORDERED_CHAIN_CANDIDATE,
  TAGGED_TABLE_CANDIDATE,
  runWitnessDemo,
} from "../examples/witness-coeffects.ts";
import { Context, defineComponent } from "../src/index.ts";
import {
  auditCandidateDfy,
  auditCandidateTs,
  createVerifiedCoeffectComponent,
  verifyCoeffectWitness,
  type VerifiedCoeffectRuntime,
} from "../src/witness.ts";

test("Witness static audits reject trust escapes, ambient I/O, axioms, and host-symbol redefinition", () => {
  assert.match(auditCandidateTs(`//@ assume\nexport function f() {}`) ?? "", /trust-escape/);
  assert.match(auditCandidateTs(`export function f() { return eval("1"); }`) ?? "", /eval/);
  assert.match(auditCandidateTs(`export function f() { return Math.random(); }`) ?? "", /impure/);
  assert.equal(auditCandidateTs(TAGGED_TABLE_CANDIDATE.sourceTs), null);

  assert.match(auditCandidateDfy(`lemma Foo() { assume false; }`) ?? "", /assume/);
  assert.match(auditCandidateDfy(`lemma {:verify false} Foo() {}`) ?? "", /verify false/);
  assert.match(auditCandidateDfy(`include "evil.dfy"`) ?? "", /include/);
  assert.match(
    auditCandidateDfy(`ghost predicate HostObsEquiv(a: int, b: int) { true }`) ?? "",
    /redefining Host obligation/,
  );
  assert.equal(auditCandidateDfy(TAGGED_TABLE_CANDIDATE.proofDfy), null);
});

test("Proof-Carrying Coeffect Witnesses (Paper p. 29 + Def 8 + Def 46) via real LemmaScript + Dafny", async () => {
  // Direct verification check of each Paper p. 29 candidate
  const vOk = verifyCoeffectWitness(TAGGED_TABLE_CANDIDATE);
  assert.equal(vOk.ok, true, `Tagged table should verify: ${vOk.reason}`);
  assert.equal(vOk.stage, "verified");

  const vBroken = verifyCoeffectWitness(BROKEN_INVERSE_CANDIDATE);
  assert.equal(vBroken.ok, false);
  assert.equal(vBroken.stage, "dafny_verify");

  const vBare = verifyCoeffectWitness(BARE_SET_CANDIDATE);
  assert.equal(vBare.ok, false);
  assert.equal(vBare.stage, "dafny_verify");

  const vChain = verifyCoeffectWitness(ORDERED_CHAIN_CANDIDATE);
  assert.equal(vChain.ok, false);
  assert.equal(vChain.stage, "dafny_verify");

  const vSmuggler = verifyCoeffectWitness(AXIOM_SMUGGLER_CANDIDATE);
  assert.equal(vSmuggler.ok, false);
  assert.equal(vSmuggler.stage, "audit_dfy");

  // Full end-to-end `ctx.replace(..., { gate: createWitnessGate() })` demo + live execution!
  const { results: rows, liveExecution } = await runWitnessDemo();
  assert.equal(rows.length, 5);
  assert.deepEqual(
    rows.map((r) => [r.id, r.ok, r.stage, r.activeImpl]),
    [
      ["broken-inverse", false, "rejected_gate", "initial-store"],
      ["bare-set-untagged", false, "rejected_gate", "initial-store"],
      ["ordered-middleware-chain", false, "rejected_gate", "initial-store"],
      ["axiom-smuggler", false, "rejected_gate", "initial-store"],
      ["tagged-table", true, "committed", "tagged-table"],
    ],
  );
  // Confirm the admitted verified TypeScript functions ACTUALLY executed live & reverted cleanly!
  assert.deepEqual(liveExecution.afterBoth, { q101: 42, q202: 99, len: 2 });
  assert.deepEqual(liveExecution.afterUnloadA, { q101: -1, q202: 99, len: 1 });
  assert.deepEqual(liveExecution.afterUnloadB, { q101: -1, q202: -1, len: 0 });

  // Bypass guard: mounting a verified component directly WITHOUT passing `createWitnessGate()` fails!
  const ctx = new Context<{ store: unknown }>();
  const unapproved = createVerifiedCoeffectComponent<{ store: unknown }, "store", { entries: [] }, { tag: number; val: number }>({
    key: "store",
    candidate: TAGGED_TABLE_CANDIDATE,
    initState: () => ({ entries: [] }),
  });
  const f = ctx.use(unapproved);
  await assert.rejects(() => f.ready(), /Refusing to execute unverified coeffect/);
  await ctx.dispose();
});

test("Verified coeffect runtime snapshots initial state, arguments, and returned state", async () => {
  type TableState = { entries: Array<{ tag: number; val: number }> };
  type TableArg = { tag: number; val: number };
  interface StoreServices {
    store: VerifiedCoeffectRuntime<TableState, TableArg>;
  }

  const initial: TableState = { entries: [] };
  const ctx = new Context<StoreServices>();
  const storeComp = createVerifiedCoeffectComponent<StoreServices, "store", TableState, TableArg>({
    key: "store",
    candidate: TAGGED_TABLE_CANDIDATE,
    initState: () => initial,
    requireGateApproval: false,
  });

  const storeFiber = ctx.use(storeComp);
  await storeFiber.ready();
  const store = ctx.require("store");

  // Mutating caller-retained initial state must not affect internal coeffect state
  initial.entries.push({ tag: 999, val: 999 });
  assert.equal(store.observe(999), -1);
  assert.equal(store.getState().entries.length, 0);

  // Exact regression: A registers tag 101, caller mutates argA.tag -> 202, B registers 202,
  // A unloads (must remove 101, NOT B's 202), B unloads (must leave table empty).
  const argA: TableArg = { tag: 101, val: 42 };
  const argB: TableArg = { tag: 202, val: 99 };

  const fiberA = ctx.use(
    defineComponent<StoreServices, readonly ["store"]>({
      name: "consumer-A",
      inject: ["store"],
      apply(c, deps) {
        deps.store.apply(c, argA);
      },
    }),
  );
  await fiberA.ready();
  assert.equal(store.observe(101), 42);

  // Mutate A's argument object AND mutate getState()'s returned snapshot
  argA.tag = 202;
  argA.val = 0;
  const leaked = store.getState();
  leaked.entries[0]!.tag = 777;
  leaked.entries.push({ tag: 888, val: 888 });
  assert.equal(store.observe(101), 42);
  assert.equal(store.observe(777), -1);
  assert.equal(store.observe(888), -1);
  assert.equal(store.getState().entries.length, 1);

  const fiberB = ctx.use(
    defineComponent<StoreServices, readonly ["store"]>({
      name: "consumer-B",
      inject: ["store"],
      apply(c, deps) {
        deps.store.apply(c, argB);
      },
    }),
  );
  await fiberB.ready();
  assert.equal(store.observe(101), 42);
  assert.equal(store.observe(202), 99);

  // Unload A: must revert tag 101 and preserve B's tag 202
  await fiberA.dispose();
  assert.equal(store.observe(101), -1);
  assert.equal(store.observe(202), 99);
  assert.equal(store.getState().entries.length, 1);

  // Unload B: must revert tag 202 and leave nothing behind
  await fiberB.dispose();
  assert.equal(store.observe(101), -1);
  assert.equal(store.observe(202), -1);
  assert.equal(store.getState().entries.length, 0);

  // Non-cloneable arguments are rejected cleanly before mutating state
  assert.throws(
    () => store.apply(ctx, { tag: 303, val: (() => 1) as unknown as number }),
    /structured-cloneable/,
  );
  assert.equal(store.getState().entries.length, 0);

  await ctx.dispose();
});

test("Modular Request Pipeline example (`examples/plugin-app.ts`) end-to-end", async () => {
  const out = await runPluginAppDemo();
  assert.equal(out.prodGuestAdmin, "403 Forbidden (admin role required (v1))");
  assert.equal(out.prodAdmin, "200 OK admin(ada, auth=v1) [audited]");
  assert.equal(out.stagingAdmin, "404 Not Found");
  assert.match(out.brokenReplace, /^rolled_back/);
  assert.equal(out.goodReplace, "committed (replaced=1)");
  assert.equal(out.afterUpgradeGuest, '403 Forbidden (role "user" denied by v2-strict)');
  // Verify dependent-before-provider teardown order: users:down & admin:down appear BEFORE router:down
  const lastRouterDown = out.afterRouterDisposeLog.indexOf("router:down");
  const lastAdminDown = out.afterRouterDisposeLog.lastIndexOf("admin:down");
  assert.ok(lastAdminDown >= 0 && lastRouterDown > lastAdminDown, "Admin must unload before router");
});
