import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import test from "node:test";
import { runInNewContext } from "node:vm";
import ts from "typescript";

// /track renders as dynamic (no s-maxage), and every lookup reads the ledger, the PR lists and the receipts. The Worker
// keeps one copy per URL for a minute and never serves it past that (worker/entry.ts: ROUTE_TTL, SEARCH_ONLY, NO_STALE).
const source = readFileSync(new URL("../worker/entry.ts", import.meta.url), "utf8");

function worker(stored, renderHeaders = {}) {
  const renders = [];
  const writes = [];
  const queued = [];
  const module = { exports: {} };
  const handler = { fetch: req => {
    renders.push(req.url);
    return new Response("lookup", { headers: { "Content-Type": "text/html", "Cache-Control": "private, no-store", ...renderHeaders } });
  }};
  const cache = {
    async match(req) {
      const hit = stored.get(req.url);
      return hit ? new Response(hit.body, { headers: hit.headers }) : undefined;
    },
    async put(req, res) {
      writes.push({ url: req.url, cacheControl: res.headers.get("cache-control"), until: Number(res.headers.get("x-page-cache-fresh-until")) });
      stored.set(req.url, { body: await res.text(), headers: Object.fromEntries(res.headers) });
    },
  };
  const code = ts.transpile(source, { module: ts.ModuleKind.CommonJS, esModuleInterop: true });
  runInNewContext(code, {
    exports: module.exports, module, Headers, Request, Response, URL, setTimeout, console, caches: { default: cache },
    require(specifier) {
      if (specifier === "vinext/server/fetch-handler") return handler;
      if (specifier === "virtual:vite-rsc/assets-manifest") return {};
      throw new Error("Unexpected worker dependency: " + specifier);
    },
  });
  const fetch = async (url, ua = "Mozilla/5.0") => {
    const res = await module.exports.default.fetch(new Request(url, { headers: { "User-Agent": ua } }), {}, { waitUntil: p => queued.push(p) });
    const text = await res.text();
    await Promise.all(queued.splice(0));
    return { res, text };
  };
  return { fetch, renders, writes };
}

test("one /track lookup is rendered once a minute and stored without a stale window", async () => {
  const stored = new Map();
  const w = worker(stored);
  const url = "https://lefttosolve.com/track?q=249201";
  await w.fetch(url);
  const second = await w.fetch(url);
  assert.equal(w.renders.length, 1);
  assert.equal(second.res.headers.get("x-page-cache"), "HIT");
  assert.equal(w.writes.length, 1);
  assert.equal(w.writes[0].cacheControl, "public, max-age=60");
  assert.ok(Math.abs(w.writes[0].until - (Date.now() + 60_000)) < 5_000);
  await w.fetch("https://lefttosolve.com/track?q=249202");
  assert.equal(w.renders.length, 2, "another query is another page");
});

test("an expired /track copy is rendered again, never served stale", async () => {
  const stored = new Map();
  const w = worker(stored);
  const url = "https://lefttosolve.com/track?q=r/84916";
  await w.fetch(url);
  for (const entry of stored.values()) entry.headers["x-page-cache-fresh-until"] = String(Date.now() - 1);
  const again = await w.fetch(url);
  assert.equal(w.renders.length, 2);
  assert.equal(again.res.headers.get("x-page-cache"), null);
});

test("crawlers get the same one-minute copy of /track, other pages keep their day of stale", async () => {
  const w = worker(new Map());
  await w.fetch("https://lefttosolve.com/track?q=abc", "Googlebot/2.1");
  assert.equal(w.writes[0].cacheControl, "public, max-age=60");
  await w.fetch("https://lefttosolve.com/a/abc");
  assert.equal(w.writes[1].cacheControl, `public, max-age=${300 + 24 * 3600}`);
});

test("live and feed have bounded stale windows, including crawler requests", async () => {
  for (const ua of ["Mozilla/5.0", "Googlebot/2.1"]) {
    const w = worker(new Map(), { "x-vinext-cache": "MISS" });
    await w.fetch("https://lefttosolve.com/live", ua);
    await w.fetch("https://lefttosolve.com/feed", ua);
    assert.deepEqual(w.writes.map(x => x.cacheControl), ["public, max-age=120", "public, max-age=300"]);
  }
});
