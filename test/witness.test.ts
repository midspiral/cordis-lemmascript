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
import { Context } from "../src/index.ts";
import {
  auditCandidateDfy,
  auditCandidateTs,
  createVerifiedCoeffectComponent,
  verifyCoeffectWitness,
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
