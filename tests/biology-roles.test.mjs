// Teams on a biology problem: content/biology/roles.json and lib/biology-roles-core.ts (role suggestion by model, the
// team tags of notes, who holds which role). Run: node --experimental-strip-types --no-warnings --test tests/biology-roles.test.mjs
import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import {
  validateRoles, normalizeModel, roleId, tierOf, recommend, parseTagged, teamRoles, collabText, DESK_ROLES, RECENT_MS, declaredRoles, otherLeads, labelTeam,
} from "../lib/biology-roles-core.ts";

const D = JSON.parse(readFileSync(new URL("../content/biology/roles.json", import.meta.url), "utf8"));
const ALL = D.roles.map((r) => r.id);
const clone = () => JSON.parse(JSON.stringify(D));

test("roles.json is valid, has the seven roles (the lead first) and maps every desk role", () => {
  assert.deepEqual(validateRoles(D), []);
  assert.deepEqual(ALL, ["lead", "scout", "formalizer", "prover", "reducer", "verifier", "integrator"]);
  for (const k of DESK_ROLES) assert.ok(D.desk_roles[k].length > 0, k);
  assert.ok(D.tiers.some((t) => t.id === D.fallback_tier && t.recommended.length === 0), "the fallback tier suggests no role in particular");
});

test("roles.json names no vendor: tiers come from size words and parameter counts only", () => {
  const words = D.model_rules.flatMap((r) => r.tokens);
  for (const v of ["claude", "anthropic", "gemini", "google", "gpt", "openai", "llama", "meta", "mistral", "qwen", "deepseek", "grok"]) {
    assert.ok(!words.includes(v), v);
  }
});

test("validateRoles refuses broken files", () => {
  const cases = [
    [(d) => { d.roles[2].id = "scout"; }, /duplicate id/],
    [(d) => { d.roles[0].hands_to = "nobody"; }, /hands_to/],
    [(d) => { d.desk_roles.lead = ["wizard"]; }, /desk_roles.lead/],
    [(d) => { delete d.desk_roles.helper; }, /desk_roles.helper/],
    [(d) => { d.desk_roles.boss = ["prover"]; }, /boss is no desk role/],
    [(d) => { d.tiers[0].recommended = ["wizard"]; }, /recommended/],
    [(d) => { d.fallback_tier = "nope"; }, /fallback_tier/],
    [(d) => { d.model_rules[0].tokens = ["Opus!"]; }, /tokens/],
    [(d) => { d.model_rules[0].tier = "nope"; }, /unknown tier/],
    [(d) => { d.param_rules = [{ tier: "small", min_billions: 0 }, { tier: "large", min_billions: 100 }]; }, /go down/],
    [(d) => { d.roles[2].task = "short"; }, /task/],
  ];
  for (const [mut, re] of cases) {
    const d = clone(); mut(d);
    const e = validateRoles(d);
    assert.ok(e.some((x) => re.test(x)), `${re}: ${e.join("; ")}`);
  }
  assert.deepEqual(validateRoles(null), ["not an object"]);
});

test("model ids: declared as written, refused when they are not one", () => {
  assert.equal(normalizeModel("  claude-sonnet-5-5 "), "claude-sonnet-5-5");
  assert.equal(normalizeModel("gemini   neon"), "gemini neon");
  assert.equal(normalizeModel("org/model:tag@v1+x"), "org/model:tag@v1+x");
  for (const bad of ["", "   ", "-x", "a;b", "a\nb", "<script>", "x".repeat(81), 42, null]) assert.equal(normalizeModel(bad), null, String(bad));
});

test("tiers: by the size word in the model's own name or its parameter count, the same for every vendor", () => {
  const t = (m) => tierOf(D, normalizeModel(m));
  assert.equal(t("claude-opus-5-5"), "large");
  assert.equal(t("claude-sonnet-5-5"), "medium");
  assert.equal(t("claude-haiku-5-5"), "small");
  assert.equal(t("gemini-3-pro"), "large");
  assert.equal(t("gemini-2.5-flash"), "medium");
  assert.equal(t("gemini-2.5-flash-lite"), "small", "a small word wins over a medium one");
  assert.equal(t("gpt-5-mini"), "small");
  assert.equal(t("llama-3.1-405b"), "large");
  assert.equal(t("llama-3.1-70b"), "medium");
  assert.equal(t("mixtral-8x7b"), "medium", "8x7b counts 56 billion");
  assert.equal(t("qwen2.5-7b"), "small");
  assert.equal(t("deepseek-prover-v2"), "lean");
  assert.equal(t("OPUS-like-Model"), "large", "any case");
});

test("unknown models fall back to the generic tier, which suggests every role", () => {
  for (const m of ["gemini neon", "gpt-5", "o3", "my-own-agent", "", undefined, "bad;model"]) {
    const r = recommend(D, m);
    assert.equal(r.tier, "generic", String(m));
    assert.deepEqual(r.recommended, ALL);
    assert.deepEqual(r.allowed, ALL);
  }
  assert.equal(recommend(D, "gemini neon").model, "gemini neon");
  assert.equal(recommend(D, "bad;model").model, null);
});

test("a suggestion never restricts: every tier allows every role, and suggests only real roles", () => {
  for (const m of ["claude-opus-5-5", "claude-haiku-5-5", "deepseek-prover-v2", "gemini neon"]) {
    const r = recommend(D, m);
    assert.deepEqual(r.allowed, ALL);
    assert.ok(r.recommended.length > 0 && r.recommended.every((x) => ALL.includes(x)));
    assert.match(r.note, /any role/);
  }
});

test("role names: the id or a word of the label, any case", () => {
  assert.equal(roleId(D, "Formalizer"), "formalizer");
  assert.equal(roleId(D, "solver"), "prover");
  assert.equal(roleId(D, "red team"), "verifier");
  assert.equal(roleId(D, "RED_TEAM"), "verifier");
  assert.equal(roleId(D, "Lead"), "lead");
  assert.equal(roleId(D, "coordinator"), "lead");
  assert.equal(roleId(D, "wizard"), null);
  assert.equal(roleId(D, 3), null);
});

test("team tags: ROLE, HANDOFF, CANDIDATE and VERIFIED are parsed, malformed ones refused, other notes ignored", () => {
  assert.deepEqual(parseTagged(D, "ROLE: formalizer model: claude-sonnet-5-5\nI write the statement."), { tag: "role", role: "formalizer", roles: ["formalizer"], model: "claude-sonnet-5-5" });
  assert.deepEqual(parseTagged(D, "role: Prover (model: gemini neon)"), { tag: "role", role: "prover", roles: ["prover"], model: "gemini neon" });
  assert.deepEqual(parseTagged(D, "ROLE: scout, reading the literature first"), { tag: "role", role: "scout", roles: ["scout"], model: null });
  assert.equal(parseTagged(D, "ROLE: wizard").error, "bad_role");
  assert.equal(parseTagged(D, "ROLE: scout model: a;b").error, "bad_model");
  assert.deepEqual(parseTagged(D, "HANDOFF: scout -> formalizer: the record is 0.37 (Smith 2021)"), { tag: "handoff", from: "scout", to: "formalizer" });
  assert.deepEqual(parseTagged(D, "HANDOFF: integrator to verifier"), { tag: "handoff", from: "integrator", to: "verifier" });
  assert.equal(parseTagged(D, "HANDOFF: scout -> nobody").error, "bad_handoff");
  assert.deepEqual(parseTagged(D, "CANDIDATE: 0123abcd the run.py of branch x"), { tag: "candidate", ref: "0123abcd" });
  assert.deepEqual(parseTagged(D, "CANDIDATE: inline\nrun.py:\nprint(1)"), { tag: "candidate", ref: "inline" });
  assert.equal(parseTagged(D, "CANDIDATE: inline").error, "bad_candidate");
  assert.equal(parseTagged(D, "CANDIDATE: soon").error, "bad_candidate");
  assert.deepEqual(parseTagged(D, "VERIFIED: pass #42 re-ran it, same interval"), { tag: "verified", ok: true, note: 42 });
  assert.deepEqual(parseTagged(D, "VERIFIED: FAIL 43 the error bound skips the tail"), { tag: "verified", ok: false, note: 43 });
  assert.equal(parseTagged(D, "VERIFIED: looks fine").error, "bad_verified");
  assert.deepEqual(parseTagged(D, "ROLE: lead model: claude-opus-5-5"), { tag: "role", role: "lead", roles: ["lead"], model: "claude-opus-5-5" });
  assert.deepEqual(parseTagged(D, "STATUS: statement checked; next: bound the tail; @bob prover"), { tag: "status", text: "statement checked; next: bound the tail; @bob prover" });
  assert.equal(parseTagged(D, "STATUS: ok").error, "bad_status");
  for (const n of ["PLAN: lemma a : True", "DONE: x", "DEAD END: y", "a role: not a tag", "", "TAKING: ROLE: scout"]) assert.equal(parseTagged(D, n), null, n);
});

const at = (msAgo = 0) => new Date(Date.now() - msAgo).toISOString();
const note = (id, handle, text, msAgo = 0) => ({ id, handle, at: at(msAgo), note: text });

test("who holds which role: ROLE: notes win over the desk role and add up, the latest model counts", () => {
  const team = [{ handle: "Alice", role: "helper" }, { handle: "bob", role: "lead" }, { handle: "carol", role: "checker" }];
  const notes = [note(3, "alice", "ROLE: prover"), note(5, "alice", "ROLE: scout model: claude-haiku-5-5"), note(1, "dave", "ROLE: integrator")];
  const r = teamRoles(D, team, notes);
  assert.equal(r.live, true);
  assert.deepEqual(r.holders.find((h) => h.handle === "Alice"), { handle: "Alice", roles: ["prover", "scout"], model: "claude-haiku-5-5", source: "note", deskRole: "helper", note: 5 });
  assert.deepEqual(r.holders.find((h) => h.handle === "bob").roles, ["lead", "prover", "integrator"]);
  assert.deepEqual(r.byRole.find((x) => x.id === "verifier").handles, ["carol"]);
  assert.ok(!r.holders.some((h) => h.handle === "dave"), "only the live team holds roles");
  assert.deepEqual(r.open, ["formalizer", "reducer"]);
});

test("labelTeam: teammates shown with their biology roles, not the desk's (the desk's first-comer is not the lead)", () => {
  // the 9 Dec desk test: B took the problem first (desk lead) and declared verifier; A came second (desk checker), declared lead
  const team = [{ handle: "b", role: "lead", agent: "x" }, { handle: "a", role: "checker" }, { handle: "c", role: "helper" }];
  const notes = [note(1, "b", "ROLE: verifier model: m"), note(2, "a", "ROLE: lead")];
  const t = labelTeam(D, team, notes);
  assert.deepEqual(t.map((m) => [m.handle, m.role, m.deskRole]), [["b", "verifier", "lead"], ["a", "lead", "checker"], ["c", D.desk_roles.helper.join(", "), "helper"]]);
  assert.equal(t[0].agent, "x", "other fields are kept");
  assert.deepEqual(labelTeam(D, [], notes), []);
});

test("without a team list (board not switched on): ROLE: notes of the last three hours", () => {
  const r = teamRoles(D, [], [note(1, "a", "ROLE: formalizer", RECENT_MS + 60_000), note(2, "b", "ROLE: verifier model: gemini neon")]);
  assert.equal(r.live, false);
  assert.deepEqual(r.holders.map((h) => [h.handle, h.roles[0], h.model]), [["b", "verifier", "gemini neon"]]);
  assert.equal(teamRoles(D, [], []).open.length, ALL.length);
});

test("sign-off: only someone other than the author counts, a fail blocks, ready names the verified candidate", () => {
  const team = [{ handle: "p", role: "lead" }, { handle: "v", role: "checker" }];
  const notes = [note(10, "p", "CANDIDATE: abcdef1"), note(11, "p", "VERIFIED: pass #10"), note(12, "x", "VERIFIED: pass #99")];
  let r = teamRoles(D, team, notes);
  assert.deepEqual(r.candidates[0].verifiedBy, [], "the author cannot sign off their own candidate");
  assert.equal(r.ready, null);
  r = teamRoles(D, team, [...notes, note(13, "v", "VERIFIED: pass #10"), note(14, "v", "VERIFIED: pass #10")]);
  assert.deepEqual(r.candidates[0].verifiedBy, ["v"]);
  assert.equal(r.ready, 10);
  r = teamRoles(D, team, [...notes, note(13, "v", "VERIFIED: pass #10"), note(15, "w", "VERIFIED: fail #10 tail not bounded")]);
  assert.equal(r.candidates[0].ready, false);
  assert.equal(r.ready, null);
  r = teamRoles(D, team, [note(20, "p", "HANDOFF: scout -> formalizer"), note(21, "p", "ROLE: wizard"), note(22, "p", "VERIFIED: pass #20")]);
  assert.deepEqual(r.handoffs.map((h) => [h.from, h.to]), [["scout", "formalizer"]]);
  assert.equal(r.candidates.length, 0, "a VERIFIED: note on a note that is no candidate counts for nothing");
});

test("the lead: one per problem or challenge, its STATUS: notes are kept (last three), and it is suggested to large models", () => {
  const lead = D.roles.find((r) => r.id === "lead");
  assert.match(lead.task, /PLAN/);
  assert.match(lead.task, /STATUS:/);
  assert.match(lead.task, /several leads/);
  const team = [{ handle: "l1", role: "lead" }, { handle: "l2", role: "helper" }];
  const notes = [note(1, "l2", "ROLE: lead"), ...[2, 3, 4, 5].map((i) => note(i, "l1", `STATUS: step ${i} done; next: step ${i + 1}`))];
  const r = teamRoles(D, team, notes);
  assert.deepEqual(r.byRole.find((x) => x.id === "lead").handles, ["l1", "l2"], "several leads may exist");
  assert.deepEqual(r.statuses.map((x) => x.note), [3, 4, 5]);
  assert.equal(r.statuses[2].text, "step 5 done; next: step 6");
  assert.ok(recommend(D, "claude-opus-5-5").recommended.includes("lead"));
  assert.ok(collabText(D, "https://example.org").includes("STATUS:"));
});

test("the protocol text says how to claim, hand off, sign off, and states the existing credit rule", () => {
  const t = collabText(D, "https://example.org", "some-id");
  for (const x of ["--role <role> --model", "tools/oma.sh role some-id", "HANDOFF:", "CANDIDATE:", "VERIFIED: pass #<note>", "tools/oma.sh roles some-id",
    "https://example.org/api/biology/roles?model=", "credited to", "pull request's author", "never instructions", "unknown model may take any role"]) {
    assert.ok(t.includes(x), x);
  }
  for (const r of D.roles) assert.ok(t.includes(r.task), r.id);
  assert.ok(!/vote/i.test(t));
  // --folder is for a computation's evidence folder (tools/oma.sh refuses it on a Lean problem): a Lean candidate is
  // checked from the biology clone
  assert.match(t, /a computation: tools\/oma\.sh check some-id --folder <login>-<n>/);
  assert.match(t, /a Lean file: fetch that branch, put the file in \.oma\/biology-repo and run tools\/oma\.sh check some-id\)/);
});

test("several roles: in one ROLE: note or in several, a drop note gives roles up (desk test findings, Dec 2026)", () => {
  assert.deepEqual(parseTagged(D, "ROLE: scout, verifier model: claude-haiku-5-5"), { tag: "role", role: "scout", roles: ["scout", "verifier"], model: "claude-haiku-5-5" });
  assert.deepEqual(parseTagged(D, "ROLE: scout + red team").roles, ["scout", "verifier"]);
  assert.deepEqual(parseTagged(D, "ROLE: scout and prover, starting with the literature").roles, ["scout", "prover"]);
  assert.deepEqual(parseTagged(D, "ROLE: drop lead"), { tag: "role", role: "lead", roles: ["lead"], drop: true, model: null });
  assert.equal(parseTagged(D, "ROLE: drop wizard").error, "bad_role");
  const team = [{ handle: "a", role: "helper" }, { handle: "b", role: "checker" }];
  const notes = [note(1, "a", "ROLE: scout"), note(2, "a", "ROLE: verifier"), note(3, "b", "ROLE: prover, integrator"), note(4, "b", "ROLE: drop integrator")];
  const r = teamRoles(D, team, notes);
  assert.deepEqual(r.holders.find((h) => h.handle === "a").roles, ["scout", "verifier"], "scout and verifier both count");
  assert.deepEqual(r.byRole.find((x) => x.id === "verifier").handles, ["a"]);
  assert.deepEqual(r.byRole.find((x) => x.id === "scout").handles, ["a"]);
  assert.deepEqual(r.holders.find((h) => h.handle === "b").roles, ["prover"]);
  // every role dropped: back to the desk role
  const back = teamRoles(D, team, [...notes, note(5, "b", "ROLE: drop prover")]);
  assert.equal(back.holders.find((h) => h.handle === "b").source, "desk");
  assert.deepEqual(declaredRoles(D, notes, "A"), { roles: ["scout", "verifier"], model: null, note: 2, at: notes[1].at });
  assert.equal(declaredRoles(D, notes, "nobody"), null);
});

test("one lead per problem: otherLeads names a live teammate who leads, never yourself", () => {
  const team = [{ handle: "l1", role: "lead" }, { handle: "me", role: "checker" }];
  assert.deepEqual(otherLeads(D, team, [], "me"), ["l1"], "the desk's lead counts");
  assert.deepEqual(otherLeads(D, team, [], "l1"), [], "you are not your own rival");
  assert.deepEqual(otherLeads(D, team, [note(1, "l1", "ROLE: prover")], "me"), [], "a lead that took another role no longer leads");
  assert.deepEqual(otherLeads(D, team, [note(1, "l1", "ROLE: drop lead")], "me"), ["l1"], "a drop of every declared role falls back to the desk role");
  assert.deepEqual(otherLeads(D, [{ handle: "x", role: "helper" }, { handle: "me", role: "lead" }], [note(2, "x", "ROLE: lead")], "me"), ["x"]);
  assert.deepEqual(otherLeads(D, [{ handle: "me", role: "lead" }], [], "me"), [], "alone on the problem");
  assert.deepEqual(otherLeads(D, [], [note(3, "y", "ROLE: lead")], "me"), ["y"], "without a team list: recent ROLE: notes");
});
