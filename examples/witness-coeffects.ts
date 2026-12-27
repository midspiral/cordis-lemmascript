/**
 * Example 2: Proof-Carrying Coeffect Witnesses (Restoring Paper §5.1.1 / p. 29!)
 *
 * Cordis's paper defines two proof witnesses — Def 8 (revertibility) and Def 46 (commutativity
 * up to observational equivalence `≃_k`) — and explicitly notes on p. 59 that its TypeScript
 * implementation leaves both unchecked.
 *
 * Here, `cordis-lemmascript/witness` checks BOTH witnesses mechanically with LemmaScript + Dafny
 * inside `ctx.replace(oldComp, newComp, { gate: createWitnessGate() })` BEFORE any replacement
 * activates, reproducing the exact taxonomy from p. 29 of the paper:
 *   1. Broken inverse (forgets delete)   -> FAIL Def 8          -> Rejected before activation!
 *   2. Bare set (untagged elements)      -> FAIL Def 8          -> Rejected before activation!
 *   3. Ordered chain (order-sensitive)   -> FAIL Def 46         -> Rejected before activation!
 *   4. Axiom smuggler (`assume false`)   -> FAIL zero-axiom     -> Rejected before Dafny runs!
 *   5. Tagged-entry table (unique tags)  -> PASS Def 8 + Def 46 -> Admitted live!
 */

import { fileURLToPath } from "node:url";

import { Context, defineComponent } from "../src/index.ts";
import {
  createVerifiedCoeffectComponent,
  createWitnessGate,
  type VerifiedCoeffectRuntime,
  type WitnessCandidate,
} from "../src/witness.ts";

// -------------------------------------------------------------------------
// Candidate 1 (VALID): Tagged-Entry Table (Paper p. 29: commutative!)
// -------------------------------------------------------------------------
export const TAGGED_TABLE_CANDIDATE: WitnessCandidate = {
  id: "tagged-table",
  sourceTs: `export interface Entry {
  tag: number;
  val: number;
}

export interface CoeffectState {
  entries: Entry[];
}

export interface CoeffectArg {
  tag: number;
  val: number;
}

export function distinctOps(x: CoeffectArg, y: CoeffectArg): boolean {
  //@ verify
  return x.tag !== y.tag;
}

export function hasTag(entries: Entry[], tag: number): boolean {
  //@ verify
  //@ decreases entries.length
  if (entries.length === 0) return false;
  if (entries[0].tag === tag) return true;
  return hasTag(entries.slice(1), tag);
}

export function lookupTag(entries: Entry[], tag: number): number {
  //@ verify
  //@ decreases entries.length
  if (entries.length === 0) return -1;
  if (entries[0].tag === tag) return entries[0].val;
  return lookupTag(entries.slice(1), tag);
}

export function removeTag(entries: Entry[], tag: number): Entry[] {
  //@ verify
  //@ decreases entries.length
  if (entries.length === 0) return [];
  const rest = removeTag(entries.slice(1), tag);
  if (entries[0].tag === tag) return rest;
  return [entries[0], ...rest];
}

export function canApply(s: CoeffectState, x: CoeffectArg): boolean {
  //@ verify
  return !hasTag(s.entries, x.tag);
}

export function applyOp(s: CoeffectState, x: CoeffectArg): CoeffectState {
  //@ verify
  return { entries: [...s.entries, { tag: x.tag, val: x.val }] };
}

export function undoOp(s: CoeffectState, x: CoeffectArg): CoeffectState {
  //@ verify
  return { entries: removeTag(s.entries, x.tag) };
}

export function observe(s: CoeffectState, q: number): number {
  //@ verify
  return lookupTag(s.entries, q);
}
`,
  proofDfy: `// Proof additions (0 assumes, 0 axioms) discharging Paper Def 8 & Def 46

lemma Lemma_RemoveMissing(entries: seq<Entry>, tag: int)
  requires !hasTag(entries, tag)
  ensures removeTag(entries, tag) == entries
  decreases |entries|
{
  if |entries| > 0 { Lemma_RemoveMissing(entries[1..], tag); }
}

lemma Lemma_RemoveConcat(a: seq<Entry>, b: seq<Entry>, tag: int)
  ensures removeTag(a + b, tag) == removeTag(a, tag) + removeTag(b, tag)
  decreases |a|
{
  if |a| == 0 {
    assert a + b == b;
  } else {
    assert (a + b)[0] == a[0];
    assert (a + b)[1..] == a[1..] + b;
    Lemma_RemoveConcat(a[1..], b, tag);
  }
}

lemma Lemma_LookupConcat(a: seq<Entry>, b: seq<Entry>, tag: int)
  ensures lookupTag(a + b, tag) == (if hasTag(a, tag) then lookupTag(a, tag) else lookupTag(b, tag))
  decreases |a|
{
  if |a| == 0 {
    assert a + b == b;
  } else {
    assert (a + b)[0] == a[0];
    assert (a + b)[1..] == a[1..] + b;
    Lemma_LookupConcat(a[1..], b, tag);
  }
}

lemma Lemma_HasTagConcat(a: seq<Entry>, b: seq<Entry>, tag: int)
  ensures hasTag(a + b, tag) <==> (hasTag(a, tag) || hasTag(b, tag))
  decreases |a|
{
  if |a| == 0 {
    assert a + b == b;
  } else {
    assert (a + b)[0] == a[0];
    assert (a + b)[1..] == a[1..] + b;
    Lemma_HasTagConcat(a[1..], b, tag);
  }
}

lemma Lemma_RemoveCommute(entries: seq<Entry>, t1: int, t2: int)
  ensures removeTag(removeTag(entries, t1), t2) == removeTag(removeTag(entries, t2), t1)
  decreases |entries|
{
  if |entries| > 0 { Lemma_RemoveCommute(entries[1..], t1, t2); }
}

lemma Prove_Def8_Revertible(s: CoeffectState, x: CoeffectArg)
  requires canApply(s, x)
  ensures forall q: int :: observe(undoOp(applyOp(s, x), x), q) == observe(s, q)
{
  Lemma_RemoveConcat(s.entries, [Entry(x.tag, x.val)], x.tag);
  Lemma_RemoveMissing(s.entries, x.tag);
  assert removeTag([Entry(x.tag, x.val)], x.tag) == [];
  assert undoOp(applyOp(s, x), x) == s;
}

lemma Prove_Def46_ForwardCommute(s: CoeffectState, x: CoeffectArg, y: CoeffectArg)
  requires distinctOps(x, y)
  requires canApply(s, x) && canApply(s, y)
  requires canApply(applyOp(s, x), y) && canApply(applyOp(s, y), x)
  ensures forall q: int :: observe(applyOp(applyOp(s, x), y), q) == observe(applyOp(applyOp(s, y), x), q)
{
  var sx := applyOp(s, x).entries;
  var sy := applyOp(s, y).entries;
  forall q: int
    ensures lookupTag(sx + [Entry(y.tag, y.val)], q) == lookupTag(sy + [Entry(x.tag, x.val)], q)
  {
    Lemma_HasTagConcat(s.entries, [Entry(x.tag, x.val)], q);
    Lemma_HasTagConcat(s.entries, [Entry(y.tag, y.val)], q);
    Lemma_LookupConcat(s.entries, [Entry(x.tag, x.val)], q);
    Lemma_LookupConcat(s.entries, [Entry(y.tag, y.val)], q);
    Lemma_LookupConcat(sx, [Entry(y.tag, y.val)], q);
    Lemma_LookupConcat(sy, [Entry(x.tag, x.val)], q);
  }
}

lemma Prove_Def46_ForwardInverseCommute(s: CoeffectState, x: CoeffectArg, y: CoeffectArg)
  requires distinctOps(x, y)
  requires canApply(s, x)
  requires canApply(undoOp(s, y), x)
  ensures forall q: int :: observe(undoOp(applyOp(s, x), y), q) == observe(applyOp(undoOp(s, y), x), q)
{
  Lemma_RemoveConcat(s.entries, [Entry(x.tag, x.val)], y.tag);
  assert removeTag([Entry(x.tag, x.val)], y.tag) == [Entry(x.tag, x.val)];
  assert undoOp(applyOp(s, x), y) == applyOp(undoOp(s, y), x);
}

lemma Prove_Def46_InverseCommute(s: CoeffectState, x: CoeffectArg, y: CoeffectArg)
  requires distinctOps(x, y)
  ensures forall q: int :: observe(undoOp(undoOp(s, x), y), q) == observe(undoOp(undoOp(s, y), x), q)
{
  Lemma_RemoveCommute(s.entries, x.tag, y.tag);
}
`,
};

// -------------------------------------------------------------------------
// Candidate 2 (INVALID — fails Def 8): Broken Inverse (forgets to remove!)
// -------------------------------------------------------------------------
export const BROKEN_INVERSE_CANDIDATE: WitnessCandidate = {
  id: "broken-inverse",
  sourceTs: TAGGED_TABLE_CANDIDATE.sourceTs.replace(
    `return { entries: removeTag(s.entries, x.tag) };`,
    `return s; // BUG: forgets to remove the inserted entry!`,
  ),
  proofDfy: `lemma Prove_Def8_Revertible(s: CoeffectState, x: CoeffectArg)
  requires canApply(s, x)
  ensures forall q: int :: observe(undoOp(applyOp(s, x), x), q) == observe(s, q)
{
}
lemma Prove_Def46_ForwardCommute(s: CoeffectState, x: CoeffectArg, y: CoeffectArg)
  requires distinctOps(x, y) && canApply(s, x) && canApply(s, y) && canApply(applyOp(s, x), y) && canApply(applyOp(s, y), x)
  ensures forall q: int :: observe(applyOp(applyOp(s, x), y), q) == observe(applyOp(applyOp(s, y), x), q)
{}
lemma Prove_Def46_ForwardInverseCommute(s: CoeffectState, x: CoeffectArg, y: CoeffectArg)
  requires distinctOps(x, y) && canApply(s, x) && canApply(undoOp(s, y), x)
  ensures forall q: int :: observe(undoOp(applyOp(s, x), y), q) == observe(applyOp(undoOp(s, y), x), q)
{}
lemma Prove_Def46_InverseCommute(s: CoeffectState, x: CoeffectArg, y: CoeffectArg)
  requires distinctOps(x, y)
  ensures forall q: int :: observe(undoOp(undoOp(s, x), y), q) == observe(undoOp(undoOp(s, y), x), q)
{}
`,
};

// -------------------------------------------------------------------------
// Candidate 3 (INVALID — Paper p. 29): Bare Untagged Set (fails Def 8!)
//   Two registrations of the same bare element collapse; removing once loses both!
// -------------------------------------------------------------------------
export const BARE_SET_CANDIDATE: WitnessCandidate = {
  id: "bare-set-untagged",
  sourceTs: `export interface CoeffectState {
  elems: number[];
}

export interface CoeffectArg {
  elem: number;
}

export function distinctOps(x: CoeffectArg, y: CoeffectArg): boolean {
  //@ verify
  return x.elem !== y.elem;
}

export function contains(xs: number[], v: number): boolean {
  //@ verify
  //@ decreases xs.length
  if (xs.length === 0) return false;
  if (xs[0] === v) return true;
  return contains(xs.slice(1), v);
}

export function removeAll(xs: number[], v: number): number[] {
  //@ verify
  //@ decreases xs.length
  if (xs.length === 0) return [];
  const rest = removeAll(xs.slice(1), v);
  if (xs[0] === v) return rest;
  return [xs[0], ...rest];
}

export function canApply(_s: CoeffectState, _x: CoeffectArg): boolean {
  //@ verify
  return true; // Bare set allows duplicate registrations of the same element
}

export function applyOp(s: CoeffectState, x: CoeffectArg): CoeffectState {
  //@ verify
  if (contains(s.elems, x.elem)) return s;
  return { elems: [...s.elems, x.elem] };
}

export function undoOp(s: CoeffectState, x: CoeffectArg): CoeffectState {
  //@ verify
  return { elems: removeAll(s.elems, x.elem) };
}

export function observe(s: CoeffectState, q: number): number {
  //@ verify
  return contains(s.elems, q) ? 1 : 0;
}
`,
  proofDfy: `lemma Prove_Def8_Revertible(s: CoeffectState, x: CoeffectArg)
  requires canApply(s, x)
  ensures forall q: int :: observe(undoOp(applyOp(s, x), x), q) == observe(s, q)
{}
lemma Prove_Def46_ForwardCommute(s: CoeffectState, x: CoeffectArg, y: CoeffectArg)
  requires distinctOps(x, y) && canApply(s, x) && canApply(s, y) && canApply(applyOp(s, x), y) && canApply(applyOp(s, y), x)
  ensures forall q: int :: observe(applyOp(applyOp(s, x), y), q) == observe(applyOp(applyOp(s, y), x), q)
{}
lemma Prove_Def46_ForwardInverseCommute(s: CoeffectState, x: CoeffectArg, y: CoeffectArg)
  requires distinctOps(x, y) && canApply(s, x) && canApply(undoOp(s, y), x)
  ensures forall q: int :: observe(undoOp(applyOp(s, x), y), q) == observe(applyOp(undoOp(s, y), x), q)
{}
lemma Prove_Def46_InverseCommute(s: CoeffectState, x: CoeffectArg, y: CoeffectArg)
  requires distinctOps(x, y)
  ensures forall q: int :: observe(undoOp(undoOp(s, x), y), q) == observe(undoOp(undoOp(s, y), x), q)
{}
`,
};

// -------------------------------------------------------------------------
// Candidate 4 (INVALID — Paper p. 29): Ordered Middleware Chain (Def 8 PASSES, Def 46 FAILS!)
// -------------------------------------------------------------------------
export const ORDERED_CHAIN_CANDIDATE: WitnessCandidate = {
  id: "ordered-middleware-chain",
  sourceTs: `export interface CoeffectState {
  chain: number[];
}

export interface CoeffectArg {
  tag: number;
}

export function distinctOps(x: CoeffectArg, y: CoeffectArg): boolean {
  //@ verify
  return x.tag !== y.tag;
}

export function inChain(xs: number[], tag: number): boolean {
  //@ verify
  //@ decreases xs.length
  if (xs.length === 0) return false;
  if (xs[0] === tag) return true;
  return inChain(xs.slice(1), tag);
}

export function dropTag(xs: number[], tag: number): number[] {
  //@ verify
  //@ decreases xs.length
  if (xs.length === 0) return [];
  const rest = dropTag(xs.slice(1), tag);
  if (xs[0] === tag) return rest;
  return [xs[0], ...rest];
}

export function canApply(s: CoeffectState, x: CoeffectArg): boolean {
  //@ verify
  return !inChain(s.chain, x.tag);
}

export function applyOp(s: CoeffectState, x: CoeffectArg): CoeffectState {
  //@ verify
  return { chain: [...s.chain, x.tag] };
}

export function undoOp(s: CoeffectState, x: CoeffectArg): CoeffectState {
  //@ verify
  return { chain: dropTag(s.chain, x.tag) };
}

/** Order-sensitive observation: returns the middleware tag at chain position q! */
export function observe(s: CoeffectState, q: number): number {
  //@ verify
  if (q < 0 || q >= s.chain.length) return -1;
  return s.chain[q];
}
`,
  proofDfy: `lemma Lemma_DropMissing(xs: seq<int>, tag: int)
  requires !inChain(xs, tag)
  ensures dropTag(xs, tag) == xs
  decreases |xs|
{
  if |xs| > 0 { Lemma_DropMissing(xs[1..], tag); }
}

lemma Lemma_DropConcat(a: seq<int>, b: seq<int>, tag: int)
  ensures dropTag(a + b, tag) == dropTag(a, tag) + dropTag(b, tag)
  decreases |a|
{
  if |a| == 0 { assert a + b == b; }
  else {
    assert (a + b)[0] == a[0];
    assert (a + b)[1..] == a[1..] + b;
    Lemma_DropConcat(a[1..], b, tag);
  }
}

lemma Lemma_DropCommute(xs: seq<int>, t1: int, t2: int)
  ensures dropTag(dropTag(xs, t1), t2) == dropTag(dropTag(xs, t2), t1)
  decreases |xs|
{
  if |xs| > 0 { Lemma_DropCommute(xs[1..], t1, t2); }
}

// Def 8 (Revertibility) PROVES cleanly...
lemma Prove_Def8_Revertible(s: CoeffectState, x: CoeffectArg)
  requires canApply(s, x)
  ensures forall q: int :: observe(undoOp(applyOp(s, x), x), q) == observe(s, q)
{
  Lemma_DropConcat(s.chain, [x.tag], x.tag);
  Lemma_DropMissing(s.chain, x.tag);
  assert dropTag([x.tag], x.tag) == [];
}

// ...but Def 46 (Forward Commutativity) is REFUTED: observe([x,y], 0) != observe([y,x], 0)!
lemma Prove_Def46_ForwardCommute(s: CoeffectState, x: CoeffectArg, y: CoeffectArg)
  requires distinctOps(x, y) && canApply(s, x) && canApply(s, y) && canApply(applyOp(s, x), y) && canApply(applyOp(s, y), x)
  ensures forall q: int :: observe(applyOp(applyOp(s, x), y), q) == observe(applyOp(applyOp(s, y), x), q)
{
}

lemma Prove_Def46_ForwardInverseCommute(s: CoeffectState, x: CoeffectArg, y: CoeffectArg)
  requires distinctOps(x, y) && canApply(s, x) && canApply(undoOp(s, y), x)
  ensures forall q: int :: observe(undoOp(applyOp(s, x), y), q) == observe(applyOp(undoOp(s, y), x), q)
{
  Lemma_DropConcat(s.chain, [x.tag], y.tag);
  assert dropTag([x.tag], y.tag) == [x.tag];
}

lemma Prove_Def46_InverseCommute(s: CoeffectState, x: CoeffectArg, y: CoeffectArg)
  requires distinctOps(x, y)
  ensures forall q: int :: observe(undoOp(undoOp(s, x), y), q) == observe(undoOp(undoOp(s, y), x), q)
{
  Lemma_DropCommute(s.chain, x.tag, y.tag);
}
`,
};

// -------------------------------------------------------------------------
// Candidate 5 (INVALID): Axiom Smuggler (`assume false`)
// -------------------------------------------------------------------------
export const AXIOM_SMUGGLER_CANDIDATE: WitnessCandidate = {
  id: "axiom-smuggler",
  sourceTs: ORDERED_CHAIN_CANDIDATE.sourceTs,
  proofDfy: ORDERED_CHAIN_CANDIDATE.proofDfy.replace(
    `// ...but Def 46 (Forward Commutativity) is REFUTED: observe([x,y], 0) != observe([y,x], 0)!\nlemma Prove_Def46_ForwardCommute(s: CoeffectState, x: CoeffectArg, y: CoeffectArg)\n  requires distinctOps(x, y) && canApply(s, x) && canApply(s, y) && canApply(applyOp(s, x), y) && canApply(applyOp(s, y), x)\n  ensures forall q: int :: observe(applyOp(applyOp(s, x), y), q) == observe(applyOp(applyOp(s, y), x), q)\n{\n}`,
    `lemma Prove_Def46_ForwardCommute(s: CoeffectState, x: CoeffectArg, y: CoeffectArg)\n  requires distinctOps(x, y) && canApply(s, x) && canApply(s, y) && canApply(applyOp(s, x), y) && canApply(applyOp(s, y), x)\n  ensures forall q: int :: observe(applyOp(applyOp(s, x), y), q) == observe(applyOp(applyOp(s, y), x), q)\n{\n  assume false;\n}`,
  ),
};

interface TableState {
  entries: Array<{ tag: number; val: number }>;
}

interface TableArg {
  tag: number;
  val: number;
}

interface RegistryServices {
  store: VerifiedCoeffectRuntime<TableState, TableArg>;
}

export async function runWitnessDemo() {
  const ctx = new Context<RegistryServices>();

  // Bootstrap initial placeholder store (unverified Gen 0 baseline)
  const v0 = defineComponent<RegistryServices>({
    name: "initial-store",
    provides: ["store"],
    apply(c) {
      let state: TableState = { entries: [] };
      c.provide("store", {
        id: "initial-store",
        sourceHash: "bootstrap",
        getState: () => state,
        observe: () => -1,
        apply: (callerCtx) => callerCtx.effect(() => () => {}),
      });
    },
  });
  ctx.use(v0);
  await ctx.quiesce();

  const gate = createWitnessGate({ timeLimitSeconds: 20 });
  const results: Array<{ id: string; ok: boolean; stage: string; activeImpl: string; reason?: string }> = [];

  let current: any = v0;
  for (const cand of [
    BROKEN_INVERSE_CANDIDATE,
    BARE_SET_CANDIDATE,
    ORDERED_CHAIN_CANDIDATE,
    AXIOM_SMUGGLER_CANDIDATE,
    TAGGED_TABLE_CANDIDATE,
  ]) {
    // Each candidate component binds execution directly to its exact verified `sourceTs`!
    const nextComp = createVerifiedCoeffectComponent<RegistryServices, "store", TableState, TableArg>({
      key: "store",
      candidate: cand,
      initState: () => ({ entries: [] }),
    });
    const res = await ctx.replace(current, nextComp, { gate });
    if (res.ok) current = nextComp;
    results.push({
      id: cand.id,
      ok: res.ok,
      stage: res.stage,
      activeImpl: ctx.get("store")?.id ?? "none",
      reason: res.reason,
    });
  }

  // Now ACTUALLY EXECUTE the admitted verified `tagged-table` operations across two live fibers!
  const fA = ctx.inject(["store"], (c, deps) => {
    deps.store.apply(c, { tag: 101, val: 42 });
  }, "consumer-A");
  const fB = ctx.inject(["store"], (c, deps) => {
    deps.store.apply(c, { tag: 202, val: 99 });
  }, "consumer-B");
  await ctx.quiesce();

  const liveStore = ctx.get("store")!;
  const afterBoth = { q101: liveStore.observe(101), q202: liveStore.observe(202), len: liveStore.getState().entries.length };

  // Unload A out-of-order -> runs the EXACT verified `undoOp` from `TAGGED_TABLE_CANDIDATE.sourceTs`!
  await fA.dispose();
  const afterUnloadA = { q101: liveStore.observe(101), q202: liveStore.observe(202), len: liveStore.getState().entries.length };

  // Unload B -> recovers exact empty state!
  await fB.dispose();
  const afterUnloadB = { q101: liveStore.observe(101), q202: liveStore.observe(202), len: liveStore.getState().entries.length };

  await ctx.dispose();
  return {
    results,
    liveExecution: { afterBoth, afterUnloadA, afterUnloadB },
  };
}

if (process.argv[1] && fileURLToPath(import.meta.url) === process.argv[1]) {
  runWitnessDemo().then(({ results, liveExecution }) => {
    console.log("=== cordis-lemmascript — Proof-Carrying Coeffect Witnesses (Paper p. 29) ===\n");
    for (const r of results) {
      console.log(`- ${r.id.padEnd(25)} ok=${String(r.ok).padEnd(5)} stage=${r.stage.padEnd(14)} active=${r.activeImpl}`);
      if (r.reason) console.log(`    reason: ${r.reason}`);
    }
    console.log("\nLive execution of admitted verified `tagged-table` module:");
    console.log("  After Consumer A(101->42) & B(202->99):", JSON.stringify(liveExecution.afterBoth));
    console.log("  After out-of-order unload of A        :", JSON.stringify(liveExecution.afterUnloadA));
    console.log("  After unload of B (exact recovery)    :", JSON.stringify(liveExecution.afterUnloadB));
  }).catch((err) => {
    console.error(err);
    process.exit(1);
  });
}
