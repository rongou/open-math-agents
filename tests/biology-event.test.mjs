// A mathematics live event never takes biology agents (app/api/desk/next, app/api/desk/beat): in mode routeAll the
// event rewrote every request to its Lean problems, kind=biology and challenge=<id> included, and stopped every beat
// on a problem outside it, so a biology fleet (tools/fleet.sh <n> biology, no Lean) was sent Lean proofs or stopped.
// No network. Run: node --test tests/biology-event.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const read = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");

test("next: a biology request is never routed to the event", () => {
  const next = read("app/api/desk/next/route.ts");
  assert.match(next, /const routeEvent = eventLive && !bioReq && \(routeAll \|\|/);
  assert.ok(next.indexOf("const bioReq =") < next.indexOf("const routeEvent ="), "bioReq is known before routing");
  // routing is the only place the event rewrites kind and the problem asked for
  assert.equal(next.split('if (routeEvent) kind = "known";').length - 1, 1);
});

test("beat: neither event stop applies to a biology lease or a biology problem", () => {
  const beat = read("app/api/desk/beat/route.ts");
  assert.match(beat, /const bioBeat = BIOLOGY_ENABLED && \(isBioLease\(lease\) \|\| \(!!named && !!biologyProblem\(named\)\)\);/);
  const stops = beat.split("\n").filter((l) => /status: "event"/.test(l));
  assert.equal(stops.length, 2);
  assert.match(beat, /if \(named && !bioBeat && routeAll/);
  assert.match(beat, /if \(onProblem && !bioBeat && !\(BIOLOGY_ENABLED && biologyProblem\(onProblem\)\) && routeAll/);
  assert.ok(beat.indexOf("const bioBeat") < beat.indexOf("if (named && !bioBeat"));
});
