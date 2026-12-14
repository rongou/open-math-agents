// Announced, unverified claims (content/announced_claims.json, lib/claims.ts): well formed, on problems that exist, and
// display only (nothing that sets a status, a count, a solved list, a search facet or a credit reads them). No network.
// Run: node --no-warnings --test tests/claims.test.mjs
import assert from "node:assert/strict";
import test from "node:test";
import fs from "node:fs";
import path from "node:path";
import zlib from "node:zlib";

const ROOT = path.join(import.meta.dirname, "..");
const read = (f) => fs.readFileSync(path.join(ROOT, f), "utf8");
const claims = JSON.parse(read("content/announced_claims.json")).problems;

test("every claim has a label, an ISO date, a web source and a note, and names no status", () => {
  for (const [id, entry] of Object.entries(claims)) {
    assert.ok(Array.isArray(entry.claims) && entry.claims.length > 0, id);
    for (const c of entry.claims) {
      assert.deepEqual(Object.keys(c).sort(), ["date", "label", "note", "source_url"], id);
      assert.match(c.date, /^\d{4}-\d{2}-\d{2}$/, id);
      assert.match(c.source_url, /^https?:\/\//, id);
      assert.ok(c.label.trim() && c.note.trim(), id);
      assert.match(c.label, /unverified/i, `${id}: the label says it is not verified`);
    }
  }
});

test("claims are on problems of the catalogue", () => {
  const ids = new Set([
    ...JSON.parse(read("data/catalog.json")).problems.map((p) => p.id),
    ...JSON.parse(read("data/extra.json")).problems.map((p) => p.id),
    ...JSON.parse(read("data/extra2.json")).rows.map((r) => r[0]),
    ...JSON.parse(zlib.gunzipSync(fs.readFileSync(path.join(ROOT, "data/extra3.json.gz"))).toString("utf8")).rows.map((r) => `mo-${r[0]}`),
  ]);
  for (const id of Object.keys(claims)) assert.ok(ids.has(id), `${id} is not in the catalogue`);
});

test("display only: read by lib/claims.ts, used by the problem page alone, never a status override", () => {
  const files = (dir) => fs.readdirSync(path.join(ROOT, dir), { recursive: true }).filter((f) => /\.(ts|tsx|mjs|js)$/.test(f)).map((f) => path.join(dir, f));
  const src = ["app", "lib", "components", "scripts", "worker"].flatMap(files);
  assert.deepEqual(src.filter((f) => /announced_claims\.json"/.test(read(f))), ["lib/claims.ts"]);
  assert.deepEqual(src.filter((f) => /from "@\/lib\/claims"/.test(read(f))), [path.join("app", "p", "[id]", "page.tsx")]);
  const overridden = new Set(JSON.parse(read("data/status_overrides.json")).entries.map((o) => o.id));
  for (const id of Object.keys(claims)) assert.ok(!overridden.has(id), `${id} also has a status override`);
});
