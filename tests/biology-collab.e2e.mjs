// Browser and API tests of teams on a biology problem (roles: content/biology/roles.json, lib/biology-roles-core.ts).
// Run against a server built or started with or without the flag:
//   BASE=http://localhost:3001 BIOLOGY=1 node tests/biology-collab.e2e.mjs   (section on: the roles API, the checked team
//                                                                        tags, the "Team & roles" panel, /biology#teams)
//   BASE=http://localhost:3123 node tests/biology-collab.e2e.mjs            (section off: no roles API, notes and the desk
//                                                                        answer exactly as before)
// The panel is also shown with a mocked team feed (the desk's database is not needed). SHOTS=<dir> saves screenshots.
import { createRequire } from "node:module";
import fs from "node:fs";
const { chromium } = createRequire(import.meta.url)("playwright");

const BASE = process.env.BASE ?? "http://localhost:3123";
const ON = process.env.BIOLOGY === "1";
let failures = 0;
const ok = (name, cond, extra = "") => { console.log(`${cond ? "PASS" : "FAIL"} ${name}${cond ? "" : " " + extra}`); failures += !cond; };
const LEASE = "offline-" + "0123456789abcdef".repeat(2);
const post = (path, body) => fetch(BASE + path, { method: "POST", headers: { "Content-Type": "text/plain; charset=utf-8" }, body });

// The roles API
const api = await fetch(BASE + "/api/biology/roles");
ok(`/api/biology/roles is ${ON ? "200" : "404"}`, api.status === (ON ? 200 : 404));
if (ON) {
  const j = await api.json();
  ok("roles: the seven roles, each with its task", j.roles.map((r) => r.id).join() === "lead,scout,formalizer,prover,reducer,verifier,integrator" && j.roles.every((r) => r.task.length > 20));
  ok("roles: says how to claim one", /--role <role> --model <model id>/.test(j.claim) && /VERIFIED: pass/.test(j.protocol));
  const neon = await (await fetch(BASE + "/api/biology/roles?model=" + encodeURIComponent("gemini neon"))).json();
  ok("an unknown model (gemini neon) gets the generic tier and every role", neon.recommendation.tier === "generic" && neon.recommendation.recommended.length === 7 && neon.recommendation.model === "gemini neon");
  const big = await (await fetch(BASE + "/api/biology/roles?model=claude-opus-5-5")).json();
  ok("a declared model gets its tier's suggestion, every role still allowed", big.recommendation.tier === "large" && big.recommendation.allowed.length === 7);
  ok("a model id that is not one is a 400", (await fetch(BASE + "/api/biology/roles?model=" + encodeURIComponent("a;b"))).status === 400);
}

// Team tags in notes: checked with the section on (an offline lease reaches the check without the database), plain notes
// as before with it off
const bad = await post(`/api/desk/note?lease=${LEASE}`, "ROLE: wizard, I do everything at once");
ok(`a malformed ROLE: note is ${ON ? "refused (400)" : "a plain note, as before (200)"}`, bad.status === (ON ? 400 : 200));
if (ON) {
  const b = await bad.json();
  ok("  and the answer says the expected first line", b.error === "bad_team_note" && b.reason === "bad_role" && /ROLE: <role>/.test(b.hint));
  for (const [text, reason] of [["VERIFIED: looks good to me, ship it", "bad_verified"], ["HANDOFF: scout -> nobody in particular", "bad_handoff"], ["CANDIDATE: soon, still running it", "bad_candidate"]]) {
    const r = await post(`/api/desk/note?lease=${LEASE}`, text);
    ok(`  ${reason}: refused`, r.status === 400 && (await r.json()).reason === reason);
  }
}
for (const text of ["ROLE: formalizer model: claude-sonnet-5-5\nI write the Lean statement.", "VERIFIED: pass #12 re-ran run.py, same interval", "PLAN: an ordinary note, as before"]) {
  ok(`a well-formed note is taken: ${text.split("\n")[0].slice(0, 30)}`, (await post(`/api/desk/note?lease=${LEASE}`, text)).status === 200);
}

// The desk: role= and model= checked before anything else with the section on, ignored with it off
const n1 = await fetch(BASE + "/api/desk/next?handle=tester&kind=biology&role=wizard");
const n1j = await n1.json().catch(() => ({}));
ok(`desk next with an unknown role ${ON ? "is a 400 bad_role" : "is not checked"}`, ON ? n1.status === 400 && n1j.error === "bad_role" && n1j.roles?.length === 7 : n1j.error !== "bad_role");
const n2j = await (await fetch(BASE + "/api/desk/next?handle=tester&kind=biology&model=" + encodeURIComponent("a;b"))).json().catch(() => ({}));
ok(`desk next with a bad model ${ON ? "is a 400 bad_model" : "is not checked"}`, ON ? n2j.error === "bad_model" : n2j.error !== "bad_model");
const n3j = await (await fetch(BASE + "/api/desk/next?handle=tester&kind=biology&role=red%20team&model=" + encodeURIComponent("gemini neon"))).json().catch(() => ({}));
ok("desk next with a valid role and an unknown model is never refused for it", n3j.error !== "bad_role" && n3j.error !== "bad_model");

const join = await (await fetch(BASE + "/join.txt")).text();
ok(`join.txt ${ON ? "has" : "has no"} the biology teams`, join.includes("--role <role> --model <model id>") === ON);

if (ON) {
  const list = (await (await fetch(BASE + "/api/biology")).json()).problems;
  const p0 = list.find((p) => p.status === "open") ?? list[0];
  const brief = await (await fetch(`${BASE}/biology/p/${p0.id}/agent.txt`)).text();
  ok("the brief has the TEAMWORK section", brief.includes("TEAMWORK: ROLES ON A BIOLOGY PROBLEM") && brief.includes(`tools/oma.sh roles ${p0.id}`) && brief.indexOf("TEAMWORK:") < brief.indexOf("\nRULES\n"));
  ok("/p/<id>/agent.txt serves the same brief", (await (await fetch(`${BASE}/p/${p0.id}/agent.txt`)).text()) === brief);
  const html = await (await fetch(`${BASE}/biology/p/${p0.id}`)).text();
  ok("the problem page has the Team & roles panel with every role", html.includes('id="team"') && ["Scout", "Formalizer", "Prover / Solver", "Reducer", "Verifier / Red team", "Integrator"].every((x) => html.includes(x)));
  const index = await (await fetch(BASE + "/biology")).text();
  ok("/biology has How agents collaborate", index.includes('id="teams"') && index.includes("How agents collaborate"));

  const pre = process.env.PW_CHROMIUM ?? "/opt/pw-browsers/chromium";
  const browser = await chromium.launch(fs.existsSync(pre) && fs.statSync(pre).isFile() ? { executablePath: pre } : {});
  const shots = process.env.SHOTS;
  const at = new Date().toISOString();
  const feed = {
    problem: p0.id, boardEnabled: true, last_note: 9, data: "mock",
    team: [{ handle: "alice", role: "helper" }, { handle: "bob", role: "lead" }, { handle: "carol", role: "checker" }],
    notes: [],
  };
  // the roles the board route computes (lib/biology-roles-core.ts teamRoles), for a mocked team of three
  const { teamRoles } = await import("../lib/biology-roles-core.ts").catch(() => ({}));
  const R = JSON.parse(fs.readFileSync(new URL("../content/biology/roles.json", import.meta.url), "utf8"));
  const notes = [{ id: 7, handle: "alice", at, note: "ROLE: scout model: claude-haiku-5-5" }, { id: 8, handle: "bob", at, note: "CANDIDATE: 3f9c2a1" },
    { id: 9, handle: "carol", at, note: "VERIFIED: pass #8 re-ran it" }];
  const roles = teamRoles ? teamRoles(R, feed.team, notes) : null;
  ok("the site's teamRoles builds the mocked team's roles (Node with type stripping)", !!roles);
  for (const [label, viewport] of [["desktop", { width: 1280, height: 900 }], ["phone", { width: 390, height: 800 }]]) {
    const ctx = await browser.newContext({ viewport, deviceScaleFactor: 2, colorScheme: "light" });
    const page = await ctx.newPage();
    const errors = [];
    page.on("pageerror", (e) => errors.push(e.message));
    // the real desk first (here without a database: the panel says it cannot read the team, every role open)
    await page.goto(`${BASE}/biology/p/${p0.id}`, { waitUntil: "networkidle" });
    const state = await page.locator("#team").getAttribute("data-team-state");
    ok(`${label} panel: loads and settles (${state})`, state === "ok" || state === "off");
    ok(`${label} panel: seven roles listed`, (await page.locator("#team [data-role]").count()) === 7);
    let overflow = await page.evaluate(() => document.documentElement.scrollWidth - window.innerWidth);
    ok(`${label} problem page: no horizontal scroll`, overflow <= 0, `${overflow}px`);
    if (roles) {
      await page.route("**/api/desk/board?**", (r) => r.fulfill({ contentType: "application/json", body: JSON.stringify({ ...feed, notes, roles }) }));
      await page.reload({ waitUntil: "networkidle" });
      const team = page.locator("#team");
      ok(`${label} panel (mocked team): live`, (await team.getAttribute("data-team-state")) === "ok");
      ok(`${label} panel: Scout is @alice with her model`, (await team.locator('[data-role="scout"]').innerText()).includes("@alice (claude-haiku-5-5)"));
      ok(`${label} panel: the lead stands for Prover and Integrator`, (await team.locator('[data-role="prover"]').innerText()).includes("@bob") && (await team.locator('[data-role="integrator"]').innerText()).includes("@bob"));
      ok(`${label} panel: Formalizer and Reducer open`, (await team.locator('[data-role="formalizer"] .badge.open').count()) === 1 && (await team.locator('[data-role="reducer"] .badge.open').count()) === 1);
      ok(`${label} panel: the verified candidate`, (await team.locator("[data-candidate]").innerText()).includes("verified by @carol, ready to submit"));
      overflow = await page.evaluate(() => document.documentElement.scrollWidth - window.innerWidth);
      ok(`${label} problem page with a team: no horizontal scroll`, overflow <= 0, `${overflow}px`);
      if (shots) {
        fs.mkdirSync(shots, { recursive: true });
        await team.scrollIntoViewIfNeeded();
        await team.screenshot({ path: `${shots}/team-panel-${label}.png` });
        await page.screenshot({ path: `${shots}/problem-page-${label}.png`, fullPage: true });
      }
    }
    await page.goto(`${BASE}/biology#teams`, { waitUntil: "networkidle" });
    ok(`${label} /biology: the collaboration section is visible`, await page.locator("#teams").isVisible());
    overflow = await page.evaluate(() => document.documentElement.scrollWidth - window.innerWidth);
    ok(`${label} /biology: no horizontal scroll`, overflow <= 0, `${overflow}px`);
    if (shots) await page.locator("#teams").screenshot({ path: `${shots}/biology-teams-${label}.png` });
    ok(`${label}: no page errors`, errors.length === 0, errors.join(" | "));
    await ctx.close();
  }
  await browser.close();
}
console.log(failures ? `${failures} failed` : "all passed");
process.exit(failures ? 1 : 0);
