// Unit tests of the biology desk's per-agent limits (lib/deskthrottle.ts). Keys are EXAMPLES. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/deskthrottle.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { DatabaseSync } from "node:sqlite";
import { BIO_ADDR_LIMIT, BIO_LIMITS, BIO_RL_BINDINGS, Throttle, addrKey, clientIpOf, readCapped, takeDb, takeShared, throttled } from "../lib/deskthrottle.ts";

test("a key over its limit waits until its oldest request leaves the window", () => {
  const t = new Throttle();
  const lim = { max: 3, perMs: 60_000 };
  assert.equal(t.take("beat:example", lim, 0), null);
  assert.equal(t.take("beat:example", lim, 10_000), null);
  assert.equal(t.take("beat:example", lim, 20_000), null);
  assert.equal(t.take("beat:example", lim, 30_000), 30);
  // another key is not affected
  assert.equal(t.take("beat:other", lim, 30_000), null);
  // a refused request does not count: once the first leaves the window, one more is allowed
  assert.equal(t.take("beat:example", lim, 60_001), null);
  assert.equal(t.take("beat:example", lim, 60_002), 10);
});

test("memory stays bounded", () => {
  const t = new Throttle(100);
  for (let i = 0; i < 1000; i++) t.take(`k${i}`, { max: 1, perMs: 60_000 }, i);
  // the most recent key is still counted
  assert.notEqual(t.take("k999", { max: 1, perMs: 60_000 }, 1000), null);
});

test("the limits leave a normal agent alone (tools/oma.sh: a beat every 7 minutes) and the answer says when to retry", () => {
  const t = new Throttle();
  for (let m = 0; m < 60; m += 7) assert.equal(t.take("beat:lease", BIO_LIMITS.beat, m * 60_000), null);
  assert.ok(BIO_LIMITS.beat.max >= 6 && BIO_LIMITS.next.max >= 10);
  const body = throttled("beat", 12, BIO_LIMITS.beat);
  assert.equal(body.error, "rate_limited");
  assert.equal(body.retry_after, 12);
});

// The shared limiter (Workers Rate Limiting binding): a fake binding that refuses past `max`, like Cloudflare's.
const fakeLimiter = (max) => {
  const n = new Map();
  return {
    calls: 0,
    async limit({ key }) {
      this.calls++;
      const c = (n.get(key) ?? 0) + 1;
      n.set(key, c);
      return { success: c <= max };
    },
  };
};

test("a burst spread over isolates is limited by the shared limiter, with a Retry-After", async () => {
  const shared = fakeLimiter(BIO_LIMITS.beat.max);
  // every request on a fresh isolate: the in-memory count alone never refuses
  const results = [];
  for (let i = 0; i < 50; i++) results.push(await takeShared(shared, new Throttle(), "beat:lease-example", BIO_LIMITS.beat, i * 2_000));
  assert.equal(results.filter((r) => r === null).length, BIO_LIMITS.beat.max);
  assert.equal(results[BIO_LIMITS.beat.max], 60);
  // another key is not affected
  assert.equal(await takeShared(shared, new Throttle(), "beat:other", BIO_LIMITS.beat, 0), null);
});

test("the in-memory count answers first and spares the shared limiter", async () => {
  const shared = fakeLimiter(1000);
  const local = new Throttle();
  const lim = { max: 2, perMs: 60_000 };
  assert.equal(await takeShared(shared, local, "note:x", lim, 0), null);
  assert.equal(await takeShared(shared, local, "note:x", lim, 1_000), null);
  assert.equal(await takeShared(shared, local, "note:x", lim, 2_000), 58);
  assert.equal(shared.calls, 2);
});

test("the limiter fails open: no binding, an error, a slow or odd answer let the request through", async () => {
  const lim = BIO_LIMITS.next;
  assert.equal(await takeShared(undefined, new Throttle(), "next:h", lim), null);
  assert.equal(await takeShared(null, new Throttle(), "next:h", lim), null);
  assert.equal(await takeShared({}, new Throttle(), "next:h", lim), null);
  assert.equal(await takeShared({ limit: async () => { throw new Error("down"); } }, new Throttle(), "next:h", lim), null);
  assert.equal(await takeShared({ limit: () => { throw new Error("sync"); } }, new Throttle(), "next:h", lim), null);
  assert.equal(await takeShared({ limit: async () => undefined }, new Throttle(), "next:h", lim), null);
  const t0 = Date.now();
  assert.equal(await takeShared({ limit: () => new Promise(() => {}) }, new Throttle(), "next:h", lim, Date.now(), 50), null);
  assert.ok(Date.now() - t0 < 1_000);
});

test("cloudflare.config.ts declares each kind's rate limiting binding with BIO_LIMITS", () => {
  const cfg = readFileSync(new URL("../cloudflare.config.ts", import.meta.url), "utf8");
  const seen = new Set();
  for (const [kind, name] of Object.entries(BIO_RL_BINDINGS)) {
    const m = cfg.match(new RegExp(`${name}:\\s*bindings\\.rateLimit\\(\\{\\s*namespace:\\s*"(\\d+)",\\s*simple:\\s*\\{\\s*limit:\\s*(\\d+),\\s*period:\\s*(\\d+)\\s*\\}`));
    assert.ok(m, `${name} is declared`);
    assert.equal(Number(m[2]), BIO_LIMITS[kind].max, `${name} limit`);
    assert.equal(Number(m[3]) * 1000, BIO_LIMITS[kind].perMs, `${name} period`);
    assert.ok(!seen.has(m[1]), "one namespace per kind");
    seen.add(m[1]);
  }
});

// The biology desk's database as the shared counter (D1 over node:sqlite; the table is created on first use).
const sqliteDb = () => {
  const d = new DatabaseSync(":memory:");
  return {
    raw: d,
    prepare(sql) {
      return {
        bind(...v) {
          return {
            async first() { const st = d.prepare(sql); return st.get(...v) ?? null; },
            async run() { d.prepare(sql).run(...v); return {}; },
          };
        },
      };
    },
  };
};

test("the database counts a burst spread over isolates and over locations (no binding)", async () => {
  const db = sqliteDb();
  const lim = BIO_LIMITS.beat;
  const t0 = 1_800_000_000_000 - (1_800_000_000_000 % 60_000); // the start of a minute
  const res = [];
  for (let i = 0; i < 50; i++) res.push(await takeShared(null, new Throttle(), "beat:lease-example", lim, t0 + i * 1_000, 500, db));
  assert.equal(res.filter((r) => r === null).length, lim.max);
  assert.equal(res[lim.max], 60 - lim.max); // the seconds left in the minute
  // another key is not affected; the next minute starts again
  assert.equal(await takeShared(null, new Throttle(), "beat:other", lim, t0 + 50_000, 500, db), null);
  assert.equal(await takeShared(null, new Throttle(), "beat:lease-example", lim, t0 + 60_000, 500, db), null);
  // one row per key
  assert.equal(db.raw.prepare("SELECT count(*) AS c FROM bio_rate").get().c, 2);
});

test("the database comes before the binding, and the binding counts when the database fails", async () => {
  const lim = { max: 2, perMs: 60_000 };
  const shared = fakeLimiter(1000);
  const db = sqliteDb();
  for (let i = 0; i < 3; i++) await takeShared(shared, new Throttle(), "note:a", lim, 0, 500, db);
  assert.equal(shared.calls, 0);
  const broken = { prepare() { throw new Error("D1 down"); } };
  const strict = fakeLimiter(2);
  const r = [];
  for (let i = 0; i < 3; i++) r.push(await takeShared(strict, new Throttle(), "note:b", lim, 0, 500, broken));
  assert.deepEqual(r, [null, null, 60]);
  // a slow database and no binding: allowed
  const slow = { prepare: () => ({ bind: () => ({ first: () => new Promise(() => {}), run: () => new Promise(() => {}) }) }) };
  assert.equal(await takeShared(null, new Throttle(), "note:c", lim, 0, 50, slow), null);
});

test("takeDb rethrows errors other than a missing table", async () => {
  const bad = { prepare: () => ({ bind: () => ({ first: async () => { throw new Error("SQLITE_BUSY"); }, run: async () => ({}) }) }) };
  await assert.rejects(takeDb(bad, "k", BIO_LIMITS.next, 0), /SQLITE_BUSY/);
});

test("the per-address limit keys on Cloudflare's address, not a client-set X-Forwarded-For", () => {
  const h = (o) => new Headers(o);
  // a client that writes its own X-Forwarded-For on each request: Cloudflare appends, CF-Connecting-IP stays the same
  assert.equal(clientIpOf(h({ "cf-connecting-ip": "192.0.2.7", "x-forwarded-for": "198.51.100.1, 192.0.2.7" })), "192.0.2.7");
  assert.equal(clientIpOf(h({ "cf-connecting-ip": "192.0.2.7", "x-forwarded-for": "198.51.100.2, 192.0.2.7" })), "192.0.2.7");
  // without Cloudflare (local runs) the old headers still answer
  assert.equal(clientIpOf(h({ "x-forwarded-for": "192.0.2.9, 10.0.0.1" })), "192.0.2.9");
  assert.equal(clientIpOf(h({ "x-real-ip": "192.0.2.10" })), "192.0.2.10");
  assert.equal(clientIpOf(h({})), null);
});

// Round 3 (9 Dec): bodies are read only up to a bound, and a fresh random lease per request is no fresh allowance.
test("readCapped reads at most maxBytes and never the rest of the body", async () => {
  let pulled = 0, cancelled = false;
  const chunk = new TextEncoder().encode("x".repeat(1000));
  const body = new ReadableStream({
    pull(c) { pulled++; if (pulled > 10_000) c.close(); else c.enqueue(chunk); },
    cancel() { cancelled = true; },
  }, { highWaterMark: 0 });
  const t = await readCapped({ body }, 2500);
  assert.equal(t.length, 2500);
  assert.ok(pulled <= 4, `read ${pulled} chunks of a 10 MB body`);
  assert.ok(cancelled, "the rest of the stream is cancelled");
  assert.equal(await readCapped({ body: null }, 10), "");
  assert.equal(await readCapped(new Request("https://example.invalid/", { method: "POST", body: "short body" }), 100), "short body");
  // a multi-byte character cut in half is dropped, not turned into a replacement character
  assert.equal(await readCapped(new Request("https://example.invalid/", { method: "POST", body: "ab\u00e9" }), 3), "ab");
});

test("random leases from one address meet the per-address limit, counted in the database", async () => {
  const db = new DatabaseSync(":memory:");
  const wrap = { prepare(sql) { const st = db.prepare(sql); return { bind(...v) { return { first: async () => st.get(...v) ?? null, run: async () => st.run(...v) }; } }; } };
  const key = addrKey("198.51.100.7");
  assert.match(key, /^addr:[0-9a-f]{8}$/);
  assert.ok(!key.includes("198"), "the address itself is not stored");
  assert.equal(addrKey(" 198.51.100.7 "), key);
  assert.notEqual(addrKey("198.51.100.8"), key);
  let refused = 0;
  for (let i = 0; i < BIO_ADDR_LIMIT.max + 5; i++) {
    // a new isolate each time (fresh in-memory Throttle): only the shared count can refuse
    if ((await takeShared(null, new Throttle(), key, BIO_ADDR_LIMIT, 1_000, 500, wrap)) !== null) refused++;
  }
  assert.equal(refused, 5);
  assert.ok(BIO_ADDR_LIMIT.max >= 10 * BIO_LIMITS.beat.max / 12 * 12, "far above a fleet's normal traffic");
});
