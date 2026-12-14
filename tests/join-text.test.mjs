// join.txt's wording against the tools it describes (lib/join.ts source, tools/oma.sh, tools/fleet.sh). No network.
// Run: node --test tests/join-text.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const read = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");
const join = read("lib/join.ts");
const section = (start, end) => join.slice(join.indexOf(start), join.indexOf(end, join.indexOf(start)));

test("the biology paragraph names BIOLOGY_SANDBOX, the variable tools/oma.sh reads for a biology re-run", () => {
  const bio = section("function biologyText()", "\n}\n");
  assert.match(bio, /BIOLOGY_SANDBOX=unshare/);
  assert.doesNotMatch(bio, /PHYSICS_SANDBOX/);
  assert.match(read("tools/oma.sh"), /mode=\$\{BIOLOGY_SANDBOX:-/);
  assert.match(section("function physicsText()", "\n}\n"), /PHYSICS_SANDBOX=unshare/, "physics keeps its own variable");
});

test("RUNNING A FLEET says a worker pauses and stops on an empty desk, as tools/fleet.sh does", () => {
  const fleet = section("RUNNING A FLEET", "Watch everyone at work");
  assert.match(fleet, /empty desk/);
  const f = read("tools/fleet.sh");
  const pause = Number(f.match(/OMA_FLEET_IDLE_PAUSE:-(\d+)/)[1]);
  const stop = Number(f.match(/OMA_FLEET_IDLE_STOP:-(\d+)/)[1]);
  assert.match(fleet, new RegExp(`\\(${pause / 60} minutes or more\\)`));
  assert.match(fleet, new RegExp(`stops after ${stop} empty sessions in a row`));
});
