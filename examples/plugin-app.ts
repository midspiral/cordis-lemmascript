/**
 * Example 1: Usable Zero-Dependency Modular Request Pipeline (`cordis-lemmascript`)
 *
 * Demonstrates everyday spatiotemporal composition with zero external dependencies:
 *   1. Reactive `provide` / `inject` dependency graph (plugins activate only when deps are ready).
 *   2. Revertible `createTaggedRegistry` (backed by Dafny-verified `tableInsert`/`tableRemove`)
 *      and scoped `EventEmitter` (`cascade` middleware + monotonic deny-only `guard`).
 *   3. `ctx.intercept("auth", ...)` policy tightening without reloading the provider.
 *   4. `ctx.isolate("router")` multi-tenant staging realm isolated from production.
 *   5. Transactional `ctx.replace()` — failed upgrade rolls back cleanly; valid upgrade swaps live.
 *   6. Dependent-before-provider teardown (Paper Thm 70) & cycle detection (Paper §6.5).
 */

import { fileURLToPath } from "node:url";

import {
  Context,
  EventEmitter,
  createTaggedRegistry,
  defineComponent,
  type AsyncDisposable,
  type GuardDecision,
  type TaggedRegistry,
} from "../src/index.ts";

interface HttpRequest {
  path: string;
  user?: { name: string; role: "guest" | "user" | "admin" };
}

interface Route {
  path: string;
  handle: (req: HttpRequest) => string;
}

interface RouterService {
  routes: TaggedRegistry<Route>;
  events: EventEmitter<{
    guard(req: HttpRequest): GuardDecision;
    handle(req: HttpRequest, next: () => string): string;
  }>;
  dispatch(req: HttpRequest): Promise<string>;
}

interface AuthService {
  version: string;
  canAccess(req: HttpRequest, policy: { requireRole?: "user" | "admin" }): GuardDecision;
}

interface AppServices {
  router: RouterService;
  auth: AuthService;
  log: string[];
}

const RouterPlugin = defineComponent<AppServices, readonly ["log"], void, RouterService>({
  name: "router",
  inject: ["log"],
  provides: ["router"],
  apply(ctx, deps) {
    const routes = createTaggedRegistry<Route>("http.routes");
    const events = new EventEmitter<{
      guard(req: HttpRequest): GuardDecision;
      handle(req: HttpRequest, next: () => string): string;
    }>({ scopeKey: "router", label: "router" });

    const service: RouterService = {
      routes,
      events,
      async dispatch(req) {
        const g = await events.guardIn(ctx, "guard", req);
        if (!g.allow) return `403 Forbidden (${g.reason})`;
        return events.cascadeIn(ctx, "handle", req, () => {
          const match = routes.values().find((r) => r.path === req.path);
          return match ? match.handle(req) : "404 Not Found";
        });
      },
    };

    const disposeProvide = ctx.provide("router", service);
    deps.log.push("router:up");
    return {
      value: service,
      dispose: async () => {
        await disposeProvide();
        deps.log.push("router:down");
      },
    };
  },
});

const AuthV1 = defineComponent<AppServices>({
  name: "auth-v1",
  provides: ["auth"],
  apply(ctx) {
    const auth: AuthService = {
      version: "v1",
      canAccess(req, policy) {
        if (!policy.requireRole) return { allow: true };
        if (!req.user) return { allow: false, reason: "missing user (v1)" };
        if (policy.requireRole === "admin" && req.user.role !== "admin") {
          return { allow: false, reason: "admin role required (v1)" };
        }
        return { allow: true };
      },
    };
    ctx.provide("auth", auth);
  },
});

const AuthBroken = defineComponent<AppServices>({
  name: "auth-broken",
  provides: ["auth"],
  apply() {
    throw new Error("corrupt auth keyfile");
  },
});

const AuthV2 = defineComponent<AppServices>({
  name: "auth-v2",
  provides: ["auth"],
  apply(ctx) {
    const auth: AuthService = {
      version: "v2-strict",
      canAccess(req, policy) {
        if (!policy.requireRole) return { allow: true };
        if (!req.user) return { allow: false, reason: "unauthenticated (v2-strict)" };
        if (policy.requireRole === "admin" && req.user.role !== "admin") {
          return { allow: false, reason: `role "${req.user.role}" denied by v2-strict` };
        }
        return { allow: true };
      },
    };
    ctx.provide("auth", auth);
  },
});

const UsersPlugin = defineComponent<AppServices, readonly ["router", "auth", "log"]>({
  name: "users-plugin",
  inject: ["router", "auth", "log"],
  apply(ctx, deps) {
    const policy = ctx.resolveIntercept<{ requireRole?: "user" | "admin" }>("auth");
    deps.router.routes.register(ctx, {
      path: "/profile",
      handle: (req) => `200 OK profile(${req.user?.name ?? "anon"}, auth=${deps.auth.version})`,
    });
    deps.router.events.on(ctx, "guard", (req) =>
      req.path === "/profile" ? deps.auth.canAccess(req, policy) : undefined,
    );
    deps.log.push(`users:up(${deps.auth.version})`);
    return () => {
      // Paper Thm 70: `deps.router` and `ctx.require("router")` stay valid during dependent teardown!
      const stillAccessible = ctx.require("router") === deps.router;
      deps.log.push(`users:down(routerStillAlive=${stillAccessible})`);
    };
  },
});

const AdminPlugin = defineComponent<AppServices, readonly ["router", "auth", "log"]>({
  name: "admin-plugin",
  inject: ["router", "auth", "log"],
  apply(ctx, deps) {
    const policy = ctx.resolveIntercept<{ requireRole?: "user" | "admin" }>("auth");
    deps.router.routes.register(ctx, {
      path: "/admin",
      handle: (req) => `200 OK admin(${req.user?.name}, auth=${deps.auth.version})`,
    });
    deps.router.events.on(ctx, "guard", (req) =>
      req.path === "/admin" ? deps.auth.canAccess(req, policy) : undefined,
    );
    deps.router.events.on(ctx, "handle", (req, next) => {
      const res = next();
      return `${res} [audited]`;
    });
    deps.log.push(`admin:up(${deps.auth.version})`);
    return () => {
      deps.log.push("admin:down");
    };
  },
});

export async function runPluginAppDemo(): Promise<{
  prodGuestAdmin: string;
  prodAdmin: string;
  stagingAdmin: string;
  brokenReplace: string;
  goodReplace: string;
  afterUpgradeGuest: string;
  afterRouterDisposeLog: string[];
}> {
  const ctx = new Context<AppServices>();
  const log: string[] = [];
  ctx.provide("log", log);

  // Mount consumers BEFORE providers: reactive coeffects hold them `inactive` until deps arrive!
  ctx.intercept("auth", { requireRole: "user" }).use(UsersPlugin);
  ctx.intercept("auth", { requireRole: "admin" }).use(AdminPlugin);

  // Now mount providers
  const routerFiber = ctx.use(RouterPlugin);
  ctx.use(AuthV1);
  await ctx.quiesce();

  const prodRouter = await routerFiber.ready();
  const prodGuestAdmin = await prodRouter.dispatch({ path: "/admin", user: { name: "alice", role: "user" } });
  const prodAdmin = await prodRouter.dispatch({ path: "/admin", user: { name: "ada", role: "admin" } });

  // Isolated staging realm for `"router"`: shares `"auth"` and `"log"`, completely separate routes!
  const stagingCtx = ctx.isolate("router");
  const stagingRouterFiber = stagingCtx.use(RouterPlugin);
  stagingCtx.use(UsersPlugin);
  await ctx.quiesce();
  const stagingRouter = await stagingRouterFiber.ready();
  const stagingAdmin = await stagingRouter.dispatch({ path: "/admin", user: { name: "ada", role: "admin" } });

  // Transactional replace #1: broken replacement automatically rolls back to AuthV1!
  const bad = await ctx.replace(AuthV1, AuthBroken);

  // Transactional replace #2: valid replacement swaps cleanly to AuthV2!
  const good = await ctx.replace(AuthV1, AuthV2);
  const afterUpgradeGuest = await prodRouter.dispatch({ path: "/admin", user: { name: "alice", role: "user" } });

  // Dependent-before-provider teardown (Paper Thm 70): disposing prod router unloads its dependents FIRST!
  await routerFiber.dispose();
  await ctx.dispose();

  return {
    prodGuestAdmin,
    prodAdmin,
    stagingAdmin,
    brokenReplace: `${bad.stage} (${bad.reason})`,
    goodReplace: `${good.stage} (replaced=${good.replaced})`,
    afterUpgradeGuest,
    afterRouterDisposeLog: log,
  };
}

if (process.argv[1] && fileURLToPath(import.meta.url) === process.argv[1]) {
  runPluginAppDemo().then((out) => {
    console.log("=== cordis-lemmascript — Modular Request Pipeline Example ===\n");
    console.log("Prod /admin (user)     :", out.prodGuestAdmin);
    console.log("Prod /admin (admin)    :", out.prodAdmin);
    console.log("Staging /admin (iso!)  :", out.stagingAdmin);
    console.log("Replace -> AuthBroken  :", out.brokenReplace);
    console.log("Replace -> AuthV2      :", out.goodReplace);
    console.log("After upgrade (user)   :", out.afterUpgradeGuest);
    console.log("Lifecycle order log    :", out.afterRouterDisposeLog.join(" -> "));
  }).catch((err) => {
    console.error(err);
    process.exit(1);
  });
}
