import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { runInNewContext } from "node:vm";
import ts from "typescript";

function load(path, imports, env = {}) {
  const code = ts.transpile(readFileSync(new URL("../" + path, import.meta.url), "utf8"),
    { module: ts.ModuleKind.CommonJS, target: ts.ScriptTarget.ES2022 });
  const exports = {};
  runInNewContext(code, { exports, process: { env }, URL, console, require: name => imports[name] ?? {} });
  return exports;
}

const flags = { OMA_SUPABASE_SWARM: "0", OMA_SUPABASE_TELEMETRY: "0" };
function desk(bindings, online = true) {
  return load("lib/db.ts", { "cloudflare:workers": { env: bindings } },
    online ? { SUPABASE_URL: "https://example.invalid", SUPABASE_PUBLISHABLE_KEY: "test", OMA_DB_SECRET: "test" } : {});
}

test("optional RPC overrides are independent and only affect the configured Postgres desk", () => {
  for (const feature of ["SWARM", "TELEMETRY"]) {
    assert.equal(desk(flags).postgresRouteOff("main", feature), true);
    assert.equal(desk(flags).postgresRouteOff("bio", feature), false);
    assert.equal(desk(flags, false).postgresRouteOff("main", feature), false);
    assert.equal(desk({}).postgresRouteOff("main", feature), false);
  }
  assert.equal(desk({ OMA_SUPABASE_SWARM: "0" }).postgresRouteOff("main", "TELEMETRY"), false);
});

test("an unavailable board uses existing lease, heartbeat and notes without probing missing RPCs", async () => {
  const calls = [];
  const team = load("lib/team.ts", { "@/lib/db": { ...desk(flags),
    claim2: async () => { calls.push("claim2"); return { lease: "ok" }; },
    beat: async () => { calls.push("beat2"); return { ok: true }; },
    deskCall: async name => { calls.push(name); return []; },
  } });
  assert.equal((await team.claimTeam("p", "user", "agent", null, 1)).lease, "ok");
  assert.equal((await team.beatTeam("lease", 0)).ok, true);
  assert.equal((await team.getFeed("p")).boardOn, false);
  await assert.rejects(team.getBoard("p"), team.BoardOff);
  assert.deepEqual(calls, ["claim2", "beat2", "events"]);
});

test("disabled telemetry still validates input and reports non-storage", async () => {
  const route = load("app/api/desk/telemetry/route.ts", { "@/lib/db": desk(flags),
    "@/lib/desk": { UUID: /^test$/, guarded: fn => fn, json: (body, status) => ({ body, status }) },
    "@/lib/deskoffline": { OFFLINE_LEASE: /^offline$/ } });
  const send = async delta => route.POST({ url: "https://example.invalid/?lease=test", json: async () => ({ lean_attempt_delta: delta }) });
  assert.equal((await send(3)).status, 400);
  const result = await send(1);
  assert.equal(result.status, 202);
  assert.equal(result.body.stored, false);
});
