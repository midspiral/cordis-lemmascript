/**
 * First-Class Structured Coeffects (`(V_k, A_k)`, Paper Def 29, Def 31, Def 44, Def 46).
 *
 * Lets library users define revertible, observationally commutative coeffects whose
 * operations automatically compose with `ctx.effect(...)` so unloading any consumer
 * cleanly reverts only its own operations — even after interleaved operations by others.
 *
 * Zero runtime dependencies.
 */

import type { AsyncDisposable } from "./effects.ts";
import {
  tableHasTag,
  tableInsert,
  tableLookup,
  tableRemove,
  type TaggedEntry,
} from "./kernel.ts";

/** Result of a single coeffect operation `a(x)(v) = (v', g, b)` (Paper Def 29). */
export interface CoeffectOpResult<V, Out = void> {
  /** Next value `v' : V_k`. */
  state: V;
  /** Left inverse `g : V_k -> V_k` reverting this operation (Paper Def 8). */
  undo: (current: V) => V;
  /** Outcome `b : B_a` returned to the caller. */
  outcome: Out;
}

export type CoeffectOp<V, Arg = void, Out = void> = (
  state: V,
  arg: Arg,
) => CoeffectOpResult<V, Out>;

export interface CoeffectSpec<
  V,
  Ops extends Record<string, CoeffectOp<V, any, any>>,
> {
  /** Logical coeffect key `k`. */
  readonly key: string;
  /** Create the initial value `v_0 : V_k`. */
  readonly init: () => V;
  /** Coeffect operations `A_k`, each returning `(state', undo, outcome)`. */
  readonly ops: Ops;
  /**
   * Observational equivalence `≃_k` (Paper Def 31), used by runtime property checks
   * and testing. Defaults to structural JSON equality.
   */
  readonly equiv?: (a: V, b: V) => boolean;
}

/** Minimal context interface required to run a tracked coeffect operation. */
export interface EffectfulContext {
  effect(setup: () => () => void, label?: string): AsyncDisposable;
}

export interface CoeffectInstance<
  V,
  Ops extends Record<string, CoeffectOp<V, any, any>>,
> {
  readonly key: string;
  /** Read the current state `v : V_k`. */
  getState(): V;
  /**
   * Perform operation `name` on this coeffect, tracked as a revertible effect on `ctx`.
   * Unloading `ctx`'s fiber automatically invokes the yielded inverse `undo`.
   */
  perform<K extends keyof Ops & string>(
    ctx: EffectfulContext,
    opName: K,
    ...args: Parameters<Ops[K]>[1] extends undefined ? [arg?: Parameters<Ops[K]>[1]] : [arg: Parameters<Ops[K]>[1]]
  ): {
    outcome: ReturnType<Ops[K]>["outcome"];
    dispose: AsyncDisposable;
  };
}

/** Instantiate a live coeffect cell from a Paper Def 29 specification. */
export function createCoeffect<
  V,
  Ops extends Record<string, CoeffectOp<V, any, any>>,
>(spec: CoeffectSpec<V, Ops>): CoeffectInstance<V, Ops> {
  let current: V = spec.init();

  return {
    key: spec.key,
    getState() {
      return current;
    },
    perform(ctx, opName, ...args) {
      const op = spec.ops[opName];
      if (!op) throw new Error(`Unknown coeffect operation "${opName}" on "${spec.key}"`);
      let outcome!: ReturnType<Ops[typeof opName]>["outcome"];
      const dispose = ctx.effect(() => {
        const res = op(current, args[0]);
        current = res.state;
        outcome = res.outcome;
        return () => {
          current = res.undo(current);
        };
      }, `coeffect:${spec.key}.${opName}`);
      return { outcome, dispose };
    },
  };
}

// =========================================================================
// Ready-to-Use Verified Coeffect: Tagged Registry Table (Paper §3.4.2, p. 29)
// =========================================================================

export interface TaggedRegistry<T> {
  /** Register an item with a fresh unique tag; reverts automatically when `ctx`'s fiber unloads. */
  register(ctx: EffectfulContext, item: T): { tag: number; dispose: AsyncDisposable };
  /** Look up an item by its tag. */
  get(tag: number): T | undefined;
  /** True iff `tag` is currently registered. */
  has(tag: number): boolean;
  /** Return a snapshot of all currently registered items. */
  values(): T[];
  /** Number of currently registered items. */
  readonly size: number;
}

/**
 * Create a tagged-entry registry backed directly by the Dafny-verified `tableInsert` /
 * `tableRemove` / `tableHasTag` / `tableLookup` primitives in `src/kernel.ts`
 * (proved in `proofs/spatiotemporal_laws.dfy` to satisfy both Paper Def 8 revertibility
 * and Paper Def 46 commutativity up to observational equivalence).
 */
export function createTaggedRegistry<T>(label = "registry"): TaggedRegistry<T> {
  let nextTag = 1;
  let entries: TaggedEntry[] = [];
  const payloads = new Map<number, T>();

  return {
    register(ctx: EffectfulContext, item: T) {
      const tag = nextTag++;
      const dispose = ctx.effect(() => {
        entries = tableInsert(entries, tag, tag);
        payloads.set(tag, item);
        return () => {
          entries = tableRemove(entries, tag);
          payloads.delete(tag);
        };
      }, `${label}.register(#${tag})`);
      return { tag, dispose };
    },
    get(tag: number): T | undefined {
      const found = tableLookup(entries, tag);
      return found >= 0 ? payloads.get(found) : undefined;
    },
    has(tag: number): boolean {
      return tableHasTag(entries, tag);
    },
    values(): T[] {
      const out: T[] = [];
      for (const e of entries) {
        const val = payloads.get(e.tag);
        if (val !== undefined) out.push(val);
      }
      return out;
    },
    get size(): number {
      return entries.length;
    },
  };
}
