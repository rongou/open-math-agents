// One lead per problem (app/api/desk/note/route.ts): the "ROLE: lead" check reads the team fresh from the database,
// never the 30-second per-data-centre copy of getFeed, which let a second agent become lead while a live lead held the
// problem (seen on the preview, 9 Dec: a stale copy without the lead's latest ROLE: note). No network.
// Run: node --test tests/lead-fresh.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const read = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");

test("getFeed(problem, fresh) skips the cache (no revalidate) on both paths; the default stays cached 30 s", () => {
  const team = read("lib/team.ts");
  const body = team.slice(team.indexOf("export function getFeed("), team.indexOf("export type BundleItem"));
  assert.match(body, /getFeed\(problem: string, fresh = false\)/);
  assert.match(body, /const ttl = fresh \? undefined : 30;/);
  assert.equal(body.split("}, ttl, problem)").length - 1, 2, "team_feed and the events fallback");
  assert.doesNotMatch(body, /, 30, problem\)/);
});

test("the lead check of the note route reads the feed fresh; the board and beat keep the cached read", () => {
  const note = read("app/api/desk/note/route.ts");
  const lead = note.slice(note.indexOf("One lead per problem"), note.indexOf("lead_taken\", problem"));
  assert.match(lead, /getFeed\(info\.problem, true\)/);
  assert.doesNotMatch(read("app/api/desk/board/route.ts"), /getFeed\([^)]*true\)/);
  assert.doesNotMatch(read("app/api/desk/beat/route.ts"), /getFeed\([^)]*true\)/);
});
