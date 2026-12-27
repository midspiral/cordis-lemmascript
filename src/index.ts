/**
 * `cordis-lemmascript` — Formally Verified, Zero-Dependency Spatiotemporal Composability Library.
 *
 * Built directly from the formal calculus of:
 *   Yifan Shi, Wei Zhang, Tianyi Cui — "A Programming Paradigm for Spatiotemporal Composability"
 *   (arXiv:2608.25512)
 *
 * Exports:
 *   - `Context`, `Fiber`, `CordisError`: zero-Proxy spatiotemporal runtime driven by `src/kernel.ts`
 *   - `EventEmitter`: revertible, realm-scoped typed event bus (`emit`, `emitAsync`, `bail`,
 *                     `bailAsync`, `cascade`, and monotonic deny-only `guard`)
 *   - `createCoeffect`, `createTaggedRegistry`: first-class Paper Def 29 structured coeffects
 *   - `createManagedEffect`, `drainDisposersLifo`: Paper Def 8 / Def 17 revertible effects (#353 & #421 safe)
 *   - `src/kernel.ts`: Dafny-verified pure spatiotemporal calculus & guard predicates
 */

export * from "./kernel.ts";
export * from "./effects.ts";
export * from "./coeffect.ts";
export * from "./events.ts";
export * from "./context.ts";
