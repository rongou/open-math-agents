// The plain API's `role` on a biology problem (app/api/desk/next and beat): your biology role(s) and their tasks from
// content/biology/roles.json, never the desk's lead/checker/scout/splitter/helper with its Lean task (that one is kept
// in deskRole). Before, a client without tools/oma.sh read "role": "splitter" or "checker", which are no biology roles.
// No network. Run: node --experimental-strip-types --no-warnings --test tests/biology-own-role.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { ownRole } from "../lib/biology-roles-core.ts";

const D = JSON.parse(readFileSync(new URL("../content/biology/roles.json", import.meta.url), "utf8"));
const read = (p) => readFileSync(new URL(`../${p}`, import.meta.url), "utf8");
const BIO = new Set(D.roles.map((r) => r.id));

test("declared roles win, in order, without duplicates; their tasks come from roles.json", () => {
  const o = ownRole(D, "splitter", ["verifier", "scout", "verifier"]);
  assert.equal(o.role, "verifier, scout");
  assert.equal(o.deskRole, "splitter");
  for (const id of ["verifier", "scout"]) assert.ok(o.roleTask.includes(D.roles.find((r) => r.id === id).task), id);
  assert.doesNotMatch(o.roleTask, /desk role.s default/);
});

test("no declared role: the biology roles the desk role stands for (desk_roles), said to be a default", () => {
  for (const desk of ["lead", "checker", "scout", "splitter", "helper"]) {
    const o = ownRole(D, desk, null);
    assert.equal(o.role, D.desk_roles[desk].join(", "), desk);
    assert.equal(o.deskRole, desk);
    for (const r of o.role.split(", ")) assert.ok(BIO.has(r), `${desk} -> ${r}`);
    assert.match(o.roleTask, /desk role's default/);
  }
  assert.equal(ownRole(D, "checker", []).role, "verifier");
  assert.equal(ownRole(D, "splitter", undefined).role, "reducer");
});

test("unknown desk roles and unknown declared roles fall back safely", () => {
  assert.equal(ownRole(D, undefined, null).deskRole, "helper");
  assert.equal(ownRole(D, "bogus", null).role, D.desk_roles.helper.join(", "));
  assert.equal(ownRole(D, "lead", ["nonsense"]).role, D.desk_roles.lead.join(", "));
});

test("next's biology answer and beat override role/roleTask with the biology role, keeping deskRole", () => {
  const next = read("app/api/desk/next/route.ts");
  const bio = next.slice(next.indexOf("const files = biologySkeletons("), next.indexOf("A crowded problem asked for by name"));
  const tf = bio.indexOf("...teamFields(r,");
  const own = bio.indexOf("...biologyOwnRole(r.role,");
  assert.ok(tf > 0 && own > tf, "biologyOwnRole spread after teamFields, so it wins");
  const beat = read("app/api/desk/beat/route.ts");
  assert.match(beat, /const bioRole = bp \? biologyOwnRole\(r\.role, declared\) : null;/);
  assert.match(beat, /roleTask: roleTask\(r\.role, false, text\), \.\.\.\(bioRole \?\? \{\}\)/);
  assert.match(beat, /roleTask: roleTask\(r\.role, true, text\),\n\s+\.\.\.\(bioRole \?\? \{\}\),/);
  assert.match(read("lib/biology-roles.ts"), /export const biologyOwnRole = /);
});

test("join.txt's plain-API section says role is the biology role on a biology problem", () => {
  assert.match(read("lib/join.ts"), /on a biology problem, next and beat answer role and roleTask with your biology roles/);
});
