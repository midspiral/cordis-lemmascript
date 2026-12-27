/**
 * Proof-Carrying Coeffect Witness Gate (`cordis-lemmascript/witness`).
 *
 * Restores the two formal proof witnesses that Cordis's runtime leaves unchecked
 * (Paper §5.1.1, p. 59):
 *   1. Paper Def 8 (Revertibility): `ObsEquiv(undoOp(applyOp(s, x), x), s)`
 *   2. Paper Def 46 (Commutativity up to `≃_k`):
 *        - Forward–Forward:  `ObsEquiv(applyOp(applyOp(s, x), y), applyOp(applyOp(s, y), x))`
 *        - Forward–Inverse:  `ObsEquiv(undoOp(applyOp(s, x), y), applyOp(undoOp(s, y), x))`
 *        - Inverse–Inverse:  `ObsEquiv(undoOp(undoOp(s, x), y), undoOp(undoOp(s, y), x))`
 *
 * Node.js-only subpath export (`"cordis-lemmascript/witness"`), keeping the core library
 * (`"cordis-lemmascript"`) 100% zero-dependency and portable to browsers/Workers.
 */

import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { stripTypeScriptTypes } from "node:module";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import type { EffectfulContext } from "./coeffect.ts";
import { defineComponent, type AdmissionGate, type AdmissionVerdict, type ComponentObject, type ServiceMap } from "./context.ts";
import type { AsyncDisposable } from "./effects.ts";

const THIS_DIR = dirname(fileURLToPath(import.meta.url));
const REPO_ROOT = resolve(THIS_DIR, "..");

export interface WitnessCandidate {
  /** Candidate identifier (for diagnostics). */
  readonly id: string;
  /** Pure LemmaScript TypeScript source defining `canApply`, `applyOp`, `undoOp`, `observe`, `distinctOps`. */
  readonly sourceTs: string;
  /** Additions-only Dafny proof discharging `Prove_Def8_Revertible` and `Prove_Def46_*`. */
  readonly proofDfy: string;
}

export interface WitnessVerifyOptions {
  /** Path to LemmaScript CLI (`lsc.js`). Defaults to sibling `../LemmaScript/tools/dist/lsc.js`. */
  lscPath?: string;
  /** Path to `dafny` binary. Defaults to `DAFNY_BIN` or `command -v dafny`. */
  dafnyBin?: string;
  /** Per-check Dafny verification time limit in seconds (default `25`). */
  timeLimitSeconds?: number;
  /** Optional custom obligation Dafny file content (defaults to Paper Def 8 + Def 46 harness). */
  obligationDfy?: string;
}

export interface WitnessVerifyResult {
  readonly ok: boolean;
  readonly stage: "verified" | "audit_ts" | "audit_dfy" | "lsc_gen" | "lsc_gen_check" | "dafny_verify";
  readonly elapsedMs: number;
  readonly reason?: string;
  readonly output?: string;
}

/**
 * Immutable host proof obligation harness (Paper Def 8, Def 31, Def 46).
 *
 * Observational equivalence `HostObsEquiv` is defined strictly by the host in terms of
 * `observe(s, q)` (Paper Def 31) so a candidate cannot weaken equivalence to `true`.
 */
export const DEFAULT_COEFFECT_OBLIGATION_DFY = `// Immutable Host Proof Obligations — Paper Def 8 (Revertibility) & Def 46 (Commutativity)
// Included candidate must supply:
//   - types: CoeffectState, CoeffectArg (and int queries)
//   - functions: canApply, applyOp, undoOp, observe, distinctOps
//   - proof lemmas: Prove_Def8_Revertible, Prove_Def46_ForwardCommute,
//                   Prove_Def46_ForwardInverseCommute, Prove_Def46_InverseCommute

include "candidate.dfy"

ghost predicate HostObsEquiv(a: CoeffectState, b: CoeffectState)
{
  forall q: int :: observe(a, q) == observe(b, q)
}

lemma HostObligation_Def8_Revertible(s: CoeffectState, x: CoeffectArg)
  requires canApply(s, x)
  ensures HostObsEquiv(undoOp(applyOp(s, x), x), s)
{
  Prove_Def8_Revertible(s, x);
}

lemma HostObligation_Def46_ForwardCommute(s: CoeffectState, x: CoeffectArg, y: CoeffectArg)
  requires distinctOps(x, y)
  requires canApply(s, x) && canApply(s, y)
  requires canApply(applyOp(s, x), y) && canApply(applyOp(s, y), x)
  ensures HostObsEquiv(applyOp(applyOp(s, x), y), applyOp(applyOp(s, y), x))
{
  Prove_Def46_ForwardCommute(s, x, y);
}

lemma HostObligation_Def46_ForwardInverseCommute(s: CoeffectState, x: CoeffectArg, y: CoeffectArg)
  requires distinctOps(x, y)
  requires canApply(s, x)
  requires canApply(undoOp(s, y), x)
  ensures HostObsEquiv(undoOp(applyOp(s, x), y), applyOp(undoOp(s, y), x))
{
  Prove_Def46_ForwardInverseCommute(s, x, y);
}

lemma HostObligation_Def46_InverseCommute(s: CoeffectState, x: CoeffectArg, y: CoeffectArg)
  requires distinctOps(x, y)
  ensures HostObsEquiv(undoOp(undoOp(s, x), y), undoOp(undoOp(s, y), x))
{
  Prove_Def46_InverseCommute(s, x, y);
}
`;

function resolveLscPath(custom?: string): string {
  if (custom) return custom;
  if (process.env.LEMMASCRIPT_LSC) return process.env.LEMMASCRIPT_LSC;
  const lsRoot = process.env.LEMMASCRIPT_ROOT ?? resolve(REPO_ROOT, "../LemmaScript");
  return resolve(lsRoot, "tools/dist/lsc.js");
}

function resolveDafnyBin(custom?: string): string {
  if (custom) return custom;
  if (process.env.DAFNY_BIN) return process.env.DAFNY_BIN;
  const r = spawnSync("/bin/sh", ["-c", "command -v dafny"], { encoding: "utf8" });
  return r.status === 0 && r.stdout.trim() ? r.stdout.trim() : "dafny";
}

function stripLineComments(src: string): string {
  return src
    .replace(/\/\*[\s\S]*?\*\//g, "")
    .split("\n")
    .map((line) => line.replace(/\/\/.*$/, ""))
    .join("\n");
}

/** Static audit ensuring candidate TypeScript contains no LemmaScript trust escapes or impure host I/O. */
export function auditCandidateTs(sourceTs: string): string | null {
  if (/\/\/@\s*(assume|extern|skip|havoc|impure|autohavoc|type)\b/.test(sourceTs)) {
    return "Forbidden LemmaScript trust-escape annotation in candidate TypeScript";
  }
  const code = stripLineComments(sourceTs);
  for (const [pat, label] of [
    [/\bimport\b/, "import"],
    [/\brequire\s*\(/, "require()"],
    [/\b(eval|Function)\b/, "eval/Function"],
    [/\b(process|globalThis|fetch|Math\.random|Date)\b/, "ambient/impure API"],
  ] as const) {
    if (pat.test(code)) {
      return `Forbidden construct in pure coeffect candidate: ${label}`;
    }
  }
  return null;
}

/** Static zero-axiom audit ensuring candidate Dafny proof uses no `assume`, `axiom`, `:verify false`, or host-symbol redefinition. */
export function auditCandidateDfy(proofDfy: string): string | null {
  const code = stripLineComments(proofDfy);
  for (const [pat, label] of [
    [/\bassume\b/, "assume"],
    [/\baxiom\b/, "axiom"],
    [/\{:verify\s+false\}/, "{:verify false}"],
    [/\{:extern\b/, "{:extern}"],
    [/\binclude\b/, "include"],
    [/\b(predicate|function|lemma|method)\s+Host(ObsEquiv|Obligation_)/, "redefining Host obligation symbol"],
  ] as const) {
    if (pat.test(code)) {
      return `Forbidden Dafny construct in candidate proof: ${label}`;
    }
  }
  return null;
}

/**
 * Mechanically verify a candidate coeffect against the immutable Paper Def 8 & Def 46
 * host obligations via LemmaScript (`lsc gen` + `lsc gen-check`) and `dafny verify --verify-included-files`.
 */
export function verifyCoeffectWitness(
  candidate: WitnessCandidate,
  options: WitnessVerifyOptions = {},
): WitnessVerifyResult {
  const start = Date.now();
  const tsErr = auditCandidateTs(candidate.sourceTs);
  if (tsErr) {
    return { ok: false, stage: "audit_ts", elapsedMs: Date.now() - start, reason: tsErr };
  }
  const dfyErr = auditCandidateDfy(candidate.proofDfy);
  if (dfyErr) {
    return { ok: false, stage: "audit_dfy", elapsedMs: Date.now() - start, reason: dfyErr };
  }

  const lsc = resolveLscPath(options.lscPath);
  const dafny = resolveDafnyBin(options.dafnyBin);
  const timeLimit = options.timeLimitSeconds ?? 25;
  const obligation = options.obligationDfy ?? DEFAULT_COEFFECT_OBLIGATION_DFY;

  const workDir = mkdtempSync(join(tmpdir(), "cordis-witness-"));
  try {
    const tsFile = join(workDir, "candidate.ts");
    const dfyFile = join(workDir, "candidate.dfy");
    const oblFile = join(workDir, "obligation.dfy");

    writeFileSync(tsFile, candidate.sourceTs, "utf8");
    writeFileSync(oblFile, obligation, "utf8");

    // 1. Generate Dafny from exact candidate TypeScript
    const gen = spawnSync("node", [lsc, "gen", "--backend=dafny", tsFile], {
      cwd: workDir,
      encoding: "utf8",
    });
    if (gen.status !== 0) {
      const out = `${gen.stdout ?? ""}\n${gen.stderr ?? ""}`.trim();
      return {
        ok: false,
        stage: "lsc_gen",
        elapsedMs: Date.now() - start,
        reason: `[lsc_gen] ${out.split("\n").find((l) => /ERROR:|error/i.test(l)) ?? out.split("\n")[0] ?? "LemmaScript generation failed"}`,
        output: out,
      };
    }

    // Support either full additions-only `.dfy` files or concise proof-additions-only snippets
    const generated = readFileSync(join(workDir, "candidate.dfy.gen"), "utf8");
    const fullDfy = candidate.proofDfy.trimStart().startsWith("// Generated by lsc")
      ? candidate.proofDfy
      : `${generated}\n${candidate.proofDfy}\n`;
    writeFileSync(dfyFile, fullDfy, "utf8");

    // 2. Enforce additions-only proof correspondence (`lsc gen-check`)
    const check = spawnSync("node", [lsc, "gen-check", "--backend=dafny", tsFile], {
      cwd: workDir,
      encoding: "utf8",
    });
    if (check.status !== 0) {
      const out = `${check.stdout ?? ""}\n${check.stderr ?? ""}`.trim();
      return {
        ok: false,
        stage: "lsc_gen_check",
        elapsedMs: Date.now() - start,
        reason: `[lsc_gen_check] ${out.split("\n").find((l) => /ERROR:|fail|mismatch|diverge/i.test(l)) ?? out.split("\n")[0] ?? "Proof diverged from generated TypeScript"}`,
        output: out,
      };
    }

    // 3. Verify BOTH candidate.dfy AND obligation.dfy (`--verify-included-files`!)
    const dafnyArgs = [
      "verify",
      "--verify-included-files",
      "--verification-time-limit",
      String(timeLimit),
    ];
    if (process.env.DAFNY_SOLVER_PATH) {
      dafnyArgs.push("--solver-path", process.env.DAFNY_SOLVER_PATH);
    }
    dafnyArgs.push(oblFile);

    const ver = spawnSync(dafny, dafnyArgs, {
      cwd: workDir,
      encoding: "utf8",
    });
    const out = `${ver.stdout ?? ""}\n${ver.stderr ?? ""}`.trim();
    if (ver.status !== 0) {
      const firstErr =
        out
          .split("\n")
          .find((l) => /Error:|could not be proved|assertion might not hold|timed out/i.test(l)) ??
        out.split("\n")[0] ??
        "Dafny verification failed";
      return {
        ok: false,
        stage: "dafny_verify",
        elapsedMs: Date.now() - start,
        reason: `[dafny_verify] ${firstErr.trim()}`,
        output: out,
      };
    }

    return {
      ok: true,
      stage: "verified",
      elapsedMs: Date.now() - start,
      output: out,
    };
  } finally {
    rmSync(workDir, { recursive: true, force: true });
  }
}

export interface VerifiedCoeffectExports<S = unknown, A = unknown> {
  canApply(state: S, arg: A): boolean;
  applyOp(state: S, arg: A): S;
  undoOp(state: S, arg: A): S;
  observe(state: S, query: number): number;
  distinctOps(x: A, y: A): boolean;
}

export interface VerifiedCoeffectRuntime<S = unknown, A = unknown> {
  readonly id: string;
  readonly sourceHash: string;
  getState(): S;
  observe(query: number): number;
  /**
   * Execute the exact Dafny-verified `canApply` + `applyOp`, registering the exact
   * Dafny-verified `undoOp` via `ctx.effect(...)` so fiber unload reverts automatically.
   */
  apply(ctx: EffectfulContext, arg: A): AsyncDisposable;
}

export function hashSourceTs(sourceTs: string): string {
  return createHash("sha256").update(sourceTs, "utf8").digest("hex");
}

/**
 * Strip erasable TypeScript annotations using Node 24+'s built-in `stripTypeScriptTypes`
 * and dynamically import the exact verified module (zero external dependencies).
 */
export async function loadVerifiedCoeffectModule<S = unknown, A = unknown>(
  sourceTs: string,
): Promise<VerifiedCoeffectExports<S, A>> {
  const js = stripTypeScriptTypes(sourceTs, { mode: "strip" });
  const dataUrl = `data:text/javascript;base64,${Buffer.from(js, "utf8").toString("base64")}`;
  const mod = (await import(dataUrl)) as Record<string, unknown>;
  for (const fn of ["canApply", "applyOp", "undoOp", "observe", "distinctOps"] as const) {
    if (typeof mod[fn] !== "function") {
      throw new Error(`Verified coeffect module is missing required export "${fn}"`);
    }
  }
  return mod as unknown as VerifiedCoeffectExports<S, A>;
}

const kVerifiedSourceHash = Symbol("cordis.verifiedSourceHash");

function snapshotValue<T>(value: T, label: string): T {
  try {
    return structuredClone(value);
  } catch (err) {
    throw new Error(
      `Verified coeffect ${label} must be structured-cloneable plain data: ${err instanceof Error ? err.message : String(err)}`,
      { cause: err },
    );
  }
}

export interface VerifiedCoeffectComponentOptions<
  Services extends ServiceMap,
  K extends keyof Services & string,
  S,
> {
  readonly key: K;
  readonly candidate: WitnessCandidate;
  readonly initState: () => S;
  /** Require `createWitnessGate()` to have verified this exact candidate before booting (default `true`). */
  readonly requireGateApproval?: boolean;
}

/**
 * Build a live Cordis component whose `apply(ctx)` loads and executes the **exact**
 * `candidate.sourceTs` verified by `createWitnessGate()` — binding formal Dafny
 * verification directly to runtime execution with an immutable source snapshot.
 */
export function createVerifiedCoeffectComponent<
  Services extends ServiceMap,
  K extends keyof Services & string,
  S,
  A,
>(
  options: VerifiedCoeffectComponentOptions<Services, K, S>,
): ComponentObject<Services, readonly [], void, VerifiedCoeffectRuntime<S, A>> & {
  readonly witness: WitnessCandidate;
  readonly sourceHash: string;
} {
  const frozenCandidate: WitnessCandidate = Object.freeze({
    id: options.candidate.id,
    sourceTs: options.candidate.sourceTs,
    proofDfy: options.candidate.proofDfy,
  });
  const sourceHash = hashSourceTs(frozenCandidate.sourceTs);
  const requireGateApproval = options.requireGateApproval ?? true;

  const comp = defineComponent<Services, readonly [], void, VerifiedCoeffectRuntime<S, A>>({
    name: frozenCandidate.id,
    provides: [options.key],
    async apply(ctx) {
      if (requireGateApproval && (comp as unknown as Record<symbol, unknown>)[kVerifiedSourceHash] !== sourceHash) {
        throw new Error(
          `Refusing to execute unverified coeffect "${frozenCandidate.id}": pass through createWitnessGate() first`,
        );
      }
      const mod = await loadVerifiedCoeffectModule<S, A>(frozenCandidate.sourceTs);
      let state: S = snapshotValue(options.initState(), "initial state");

      const runtime: VerifiedCoeffectRuntime<S, A> = {
        id: frozenCandidate.id,
        sourceHash,
        getState: () => snapshotValue(state, "state"),
        observe: (q: number) => mod.observe(snapshotValue(state, "state"), q),
        apply(callerCtx: EffectfulContext, arg: A): AsyncDisposable {
          const argSnapshot = snapshotValue(arg, "argument");
          return callerCtx.effect(() => {
            if (!mod.canApply(snapshotValue(state, "state"), snapshotValue(argSnapshot, "argument"))) {
              throw new Error(`Coeffect "${frozenCandidate.id}" precondition canApply failed`);
            }
            state = snapshotValue(
              mod.applyOp(snapshotValue(state, "state"), snapshotValue(argSnapshot, "argument")),
              "returned state",
            );
            return () => {
              state = snapshotValue(
                mod.undoOp(snapshotValue(state, "state"), snapshotValue(argSnapshot, "argument")),
                "returned state",
              );
            };
          }, `verified-coeffect:${frozenCandidate.id}.apply`);
        },
      };

      const disposeProvide = ctx.provide(options.key, runtime as Services[K]);
      return {
        value: runtime,
        dispose: () => disposeProvide(),
      };
    },
  });

  return Object.assign(comp, {
    witness: frozenCandidate,
    sourceHash,
  });
}

/**
 * Helper adapter returning an `AdmissionGate` suitable for `ctx.replace(oldComp, newComp, { gate })`.
 * Any component carrying a `witness?: WitnessCandidate` property must pass LemmaScript + Dafny
 * verification of Paper Def 8 (revertibility) and Def 46 (commutativity) before activating.
 * Stamps the verified SHA-256 source hash onto `createVerifiedCoeffectComponent` instances so
 * runtime execution is bound to the exact verified TypeScript source.
 */
export function createWitnessGate(
  options: WitnessVerifyOptions = {},
): AdmissionGate<unknown> {
  return (candidate: unknown): AdmissionVerdict => {
    const w =
      candidate && (typeof candidate === "object" || typeof candidate === "function") && "witness" in candidate
        ? (candidate as { witness?: WitnessCandidate }).witness
        : undefined;
    if (!w) {
      return { ok: false, reason: "Missing proof-carrying witness metadata on component" };
    }
    const res = verifyCoeffectWitness(w, options);
    if (!res.ok) {
      return { ok: false, reason: res.reason ?? `Witness check failed at ${res.stage}` };
    }
    if (candidate && (typeof candidate === "object" || typeof candidate === "function")) {
      (candidate as Record<symbol, unknown>)[kVerifiedSourceHash] = hashSourceTs(w.sourceTs);
    }
    return { ok: true, details: `Verified Def 8 & Def 46 in ${res.elapsedMs}ms` };
  };
}
