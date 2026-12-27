#!/usr/bin/env node
import { execFileSync, spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { dirname, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), "..");
const LEMMASCRIPT_ROOT = process.env.LEMMASCRIPT_ROOT ?? resolve(ROOT, "../LemmaScript");
const LEMMASCRIPT_QUINT_ROOT = process.env.LEMMASCRIPT_QUINT_ROOT ?? resolve(ROOT, "../lemmascript-quint");
const LSC = process.env.LEMMASCRIPT_LSC ?? resolve(LEMMASCRIPT_ROOT, "tools/dist/lsc.js");
const TSC = resolve(LEMMASCRIPT_ROOT, "node_modules/typescript/bin/tsc");
const LQ = process.env.LEMMASCRIPT_QUINT_CLI ?? resolve(LEMMASCRIPT_QUINT_ROOT, "dist/cli.js");

function resolveDafnyBin() {
  if (process.env.DAFNY_BIN) return process.env.DAFNY_BIN;
  const r = spawnSync("/bin/sh", ["-c", "command -v dafny"], { encoding: "utf8" });
  return r.status === 0 && r.stdout.trim() ? r.stdout.trim() : "dafny";
}

function run(cmd, args) {
  console.log(`\n$ ${cmd} ${args.join(" ")}`);
  execFileSync(cmd, args, { cwd: ROOT, stdio: "inherit" });
}

function runExpectViolation(label, cmd, args, { mode = "sim" } = {}) {
  console.log(`\n$ [expect-violation: ${label}] ${cmd} ${args.join(" ")}`);
  const res = spawnSync(cmd, args, { cwd: ROOT, encoding: "utf8" });
  if (res.error) throw new Error(`Negative control (${label}) failed to spawn: ${res.error.message}`);
  if (res.status === 0) throw new Error(`Negative control unexpectedly passed: ${label}`);
  const out = `${res.stdout ?? ""}\n${res.stderr ?? ""}`;
  const isViolation =
    mode === "tlc"
      ? /Error:\s*Invariant\s+\S+\s+is violated\./.test(out) && /\[violation\]\s+Found an issue/i.test(out)
      : /error:\s*Invariant violated/i.test(out) || /\[violation\]\s+Found an issue/i.test(out);
  if (!isViolation) {
    throw new Error(`Negative control (${label}) failed without invariant violation:\n${out.trim()}`);
  }
  console.log(`  ✓ Negative control caught invariant violation (${label})`);
}

function assertAxiomFree(relPath) {
  const lines = readFileSync(resolve(ROOT, relPath), "utf8").split("\n");
  for (let i = 0; i < lines.length; i++) {
    const code = lines[i].replace(/\/\/.*$/, "");
    if (/\b(assume|axiom)\b/.test(code)) {
      throw new Error(`Forbidden assume/axiom in ${relPath}:${i + 1}: ${lines[i].trim()}`);
    }
  }
  console.log(`  ✓ Axiom-free check passed (${relPath})`);
}

const stages = {
  typecheck() {
    run("node", [TSC, "--noEmit"]);
    run("node", [TSC, "-p", "tsconfig.portable.json"]);
  },

  "build-lib"() {
    run("node", [TSC, "-p", "tsconfig.lib.json"]);
  },

  dafny() {
    run("node", [LSC, "gen-check", "--backend=dafny", "src/kernel.ts"]);
    assertAxiomFree("proofs/src/kernel.dfy");
    assertAxiomFree("proofs/spatiotemporal_laws.dfy");
    const args = ["verify", "--verify-included-files"];
    if (process.env.DAFNY_SOLVER_PATH) args.push("--solver-path", process.env.DAFNY_SOLVER_PATH);
    args.push("proofs/spatiotemporal_laws.dfy");
    run(resolveDafnyBin(), args);
  },

  quint() {
    run("node", [LQ, "check", "src/kernel.ts", `--lsc=${LSC}`]);
    for (const spec of [
      "specs/spatiotemporal.qnt",
      "specs/bug_no_relied_guard.qnt",
      "specs/bug_353_teardown.qnt",
      "specs/bug_realm_leak.qnt",
      "specs/bug_double_teardown.qnt",
    ]) {
      run("quint", ["typecheck", spec]);
    }
    run("quint", [
      "run",
      "specs/spatiotemporal.qnt",
      "--backend=typescript",
      "--main=spatiotemporal",
      "--invariant=Safety",
      "--max-samples=500",
      "--max-steps=35",
      "--verbosity=1",
    ]);
    runExpectViolation("no-relied-guard-sim", "quint", [
      "run",
      "specs/bug_no_relied_guard.qnt",
      "--backend=typescript",
      "--main=bug_no_relied_guard",
      "--invariant=DependentBeforeProviderInv",
      "--max-samples=800",
      "--max-steps=35",
      "--verbosity=0",
    ]);
    runExpectViolation("353-teardown-sim", "quint", [
      "run",
      "specs/bug_353_teardown.qnt",
      "--backend=typescript",
      "--main=bug_353_teardown",
      "--invariant=NoPrematureEffectUnloadInv",
      "--max-samples=800",
      "--max-steps=35",
      "--verbosity=0",
    ]);
    runExpectViolation("realm-leak-sim", "quint", [
      "run",
      "specs/bug_realm_leak.qnt",
      "--backend=typescript",
      "--main=bug_realm_leak",
      "--invariant=RealmIsolationInv",
      "--max-samples=500",
      "--max-steps=20",
      "--verbosity=0",
    ]);
    runExpectViolation("double-teardown-sim", "quint", [
      "run",
      "specs/bug_double_teardown.qnt",
      "--backend=typescript",
      "--main=bug_double_teardown",
      "--invariant=SingleTeardownInv",
      "--max-samples=500",
      "--max-steps=25",
      "--verbosity=0",
    ]);
  },

  tlc() {
    run("node", [
      LQ,
      "verify",
      "specs/spatiotemporal.qnt",
      "--main=spatiotemporal",
      "--invariant=Safety",
      "--verifier=tlc",
    ]);
    runExpectViolation(
      "no-relied-guard-tlc",
      "node",
      [LQ, "verify", "specs/bug_no_relied_guard.qnt", "--main=bug_no_relied_guard", "--invariant=DependentBeforeProviderInv", "--verifier=tlc"],
      { mode: "tlc" },
    );
    runExpectViolation(
      "353-teardown-tlc",
      "node",
      [LQ, "verify", "specs/bug_353_teardown.qnt", "--main=bug_353_teardown", "--invariant=NoPrematureEffectUnloadInv", "--verifier=tlc"],
      { mode: "tlc" },
    );
    runExpectViolation(
      "realm-leak-tlc",
      "node",
      [LQ, "verify", "specs/bug_realm_leak.qnt", "--main=bug_realm_leak", "--invariant=RealmIsolationInv", "--verifier=tlc"],
      { mode: "tlc" },
    );
    runExpectViolation(
      "double-teardown-tlc",
      "node",
      [LQ, "verify", "specs/bug_double_teardown.qnt", "--main=bug_double_teardown", "--invariant=SingleTeardownInv", "--verifier=tlc"],
      { mode: "tlc" },
    );
  },

  mutate() {
    run("node", [
      LQ,
      "mutate",
      "src/kernel.ts",
      "--spec=specs/spatiotemporal.qnt",
      "--main=spatiotemporal",
      "--invariant=Safety",
      "--fn=canInsertFiber,canRemoveFiber,canProvideBinding,canBeginLoad,canFinishLoad,canDivertLoad,canLeaveActive,canBeginDrainEffects,canCompleteUnload",
      `--lsc=${LSC}`,
      "--max-samples=200",
      "--max-steps=30",
    ]);
  },

  test() {
    stages["build-lib"]();
    run("node", ["--test", "test/core.test.ts"]);
  },

  mbt() {
    run("node", ["--test", "test/mbt.test.ts"]);
  },

  witness() {
    run("node", ["--test", "test/witness.test.ts"]);
  },

  all() {
    stages.typecheck();
    stages["build-lib"]();
    stages.dafny();
    stages.quint();
    stages.test();
    stages.mbt();
    stages.witness();
  },

  "all-tlc"() {
    stages.all();
    stages.tlc();
  },
};

const cmd = process.argv[2] ?? "all";
if (!stages[cmd]) {
  console.error(`Unknown stage "${cmd}". Available: ${Object.keys(stages).join(", ")}`);
  process.exit(1);
}
stages[cmd]();
