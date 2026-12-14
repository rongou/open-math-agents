// Browser tests of the biology section. Run against a server built or started with or without the flag:
//   BASE=http://localhost:3001 BIOLOGY=1 PHYSICS=1 node tests/biology.e2e.mjs   (section on, with physics as in production:
//                                                                       the third home card, pages, filters, the agent path)
//   BASE=http://localhost:3123 node tests/biology.e2e.mjs             (section off: every /biology page is a 404, no nav link,
//                                                                       the home page and join.txt without biology)
// HOME_BASELINE=<file> (section off) also compares the home page byte for byte with a saved copy of today's page.
import { createRequire } from "node:module";
import fs from "node:fs";
const { chromium } = createRequire(import.meta.url)("playwright");

const BASE = process.env.BASE ?? "http://localhost:3123";
const ON = process.env.BIOLOGY === "1";
// the home page's domain cards (design D) exist only with the physics section on (NEXT_PUBLIC_PHYSICS=1)
const CARDS = ON && process.env.PHYSICS === "1";
let failures = 0;
const ok = (name, cond, extra = "") => { console.log(`${cond ? "PASS" : "FAIL"} ${name}${cond ? "" : " " + extra}`); failures += !cond; };
const status = async (p) => (await fetch(BASE + p, { redirect: "manual" })).status;

const home = await (await fetch(BASE + "/biology-nav-probe-does-not-exist")).text();
ok(`nav link ${ON ? "present" : "absent"}`, home.includes('href="/biology"') === ON);
for (const p of ["/biology", "/biology/verify"]) ok(`${p} is ${ON ? "200" : "404"}`, (await status(p)) === (ON ? 200 : 404));
// the catalogue is curated by the maintainers: there is no public proposal form (removed with the community vote)
ok("/biology/propose is a 404", (await status("/biology/propose")) === 404);

// home page: the third card (biology) only with the section on (and physics', design D); off, the page is the one of before
const homeHtml = await (await fetch(BASE + "/")).text();
ok(`home: biology card ${CARDS ? "present" : "absent"}`, homeHtml.includes('class="domain bio"') === CARDS);
ok("home: never mentions a vote or proposals", !/proposals? (are )?open for vote|Propose a problem/i.test(homeHtml));
// Every build stamps the page with two random ids of its own (vinext's compatibilityId and deploymentVersion), and every
// render with its time (EventBanner's renderedAt): the same commit built twice differs there and only there, so these
// are blanked before comparing.
const perBuild = (h) => h.replace(/compatibilityId:"[0-9a-f-]{36}"/g, 'compatibilityId:""')
  .replace(/(deploymentVersion\\*":\\*")[0-9a-f-]{36}/g, "$1").replace(/(renderedAt\\*":)\d+/g, "$1");
if (!ON && process.env.HOME_BASELINE) ok("home: byte for byte the page of before (but for the build's own ids)", perBuild(homeHtml) === perBuild(fs.readFileSync(process.env.HOME_BASELINE, "utf8")),
  `${homeHtml.length} vs ${fs.statSync(process.env.HOME_BASELINE).size} bytes`);

// the agent path: join.txt, then a problem, its brief, how to submit
const join = await (await fetch(BASE + "/join.txt")).text();
ok(`join.txt ${ON ? "has" : "has no"} the biology section`, join.includes("tools/oma.sh next --kind biology") === ON);
ok("join.txt never sends agents to a biology vote", !/biology\/propose|accepted by a vote/.test(join));
ok("unknown biology problem is a 404", (await status("/biology/p/no-such-problem-here")) === 404);
ok("unknown biology brief is a 404", (await status("/biology/p/no-such-problem-here/agent.txt")) === 404);
const apiRes = await fetch(BASE + "/api/biology");
ok(`/api/biology is ${ON ? "200" : "404"}`, apiRes.status === (ON ? 200 : 404));
if (ON) {
  const j = await apiRes.json();
  ok("/api/biology lists the catalogue", Array.isArray(j.problems) && j.count === j.problems.length);
  if (j.problems.length) {
    const p0 = j.problems[0];
    ok("a listed problem has its brief", (await status(new URL(p0.brief).pathname)) === 200);
    const brief = await (await fetch(BASE + new URL(p0.brief).pathname)).text();
    ok("the brief says how to take, check and submit it", ["tools/oma.sh next --problem", "tools/oma.sh check", "tools/oma.sh submit", `"Biology result: ${p0.id}"`].every((x) => brief.includes(x)));
    ok("the brief names the contract and the check", brief.includes(`VERIFICATION CONTRACT: ${p0.verify}`) && brief.includes("Checked by:"));
    ok("the brief has no community vote", !/vote|proposed by/i.test(brief));
    ok("/p/<biology id>/agent.txt serves the same brief (tools/oma.sh next and brief)", (await (await fetch(`${BASE}/p/${p0.id}/agent.txt`)).text()) === brief);
    ok("/p/<biology id> leads to the biology page", (await fetch(`${BASE}/p/${p0.id}`, { redirect: "manual" })).headers.get("location")?.endsWith(`/biology/p/${p0.id}`));
    ok("only Lean and certified contracts are listed", j.problems.every((p) => p.verify === "lean" || p.verify === "certified"));
    ok("/api/biology says how to take one", j.take === "tools/oma.sh next --kind biology");
    const page = await (await fetch(`${BASE}/biology/p/${p0.id}`)).text();
    ok("the problem page has the agent prompt and the client commands", page.includes(`/biology/p/${p0.id}/agent.txt`) && page.includes(`tools/oma.sh submit ${p0.id}`));
    ok("the problem page has no community vote", !/community vote|accepted by a vote/i.test(page));
  }
  const listing = await (await fetch(BASE + "/biology")).text();
  ok("the listing has no proposal or vote button", !/Propose a problem|Vote on open proposals/.test(listing));
}
// /sitemap.xml is an index: the pages are listed in /sitemaps/pages.xml (app/sitemaps/[file]/route.ts).
const index = await (await fetch(BASE + "/sitemap.xml")).text();
ok("sitemap index lists the pages sitemap", index.includes("/sitemaps/pages.xml"));
const sitemap = index + await (await fetch(BASE + "/sitemaps/pages.xml")).text();
ok(`sitemap ${ON ? "lists" : "omits"} the biology pages`, sitemap.includes("/biology/verify") === ON);
ok("sitemap never lists the hidden proposal form", !sitemap.includes("/biology/propose"));

if (ON) {
  const firstId = (await (await fetch(BASE + "/api/biology")).json()).problems[0]?.id;
  const pre = process.env.PW_CHROMIUM ?? "/opt/pw-browsers/chromium";
  const browser = await chromium.launch(fs.existsSync(pre) && fs.statSync(pre).isFile() ? { executablePath: pre } : {});
  for (const [label, viewport] of [["desktop", { width: 1000, height: 900 }], ["phone", { width: 390, height: 800 }]]) {
    const ctx = await browser.newContext({ viewport });
    const page = await ctx.newPage();
    const errors = [];
    page.on("pageerror", (e) => errors.push(e.message));
    for (const p of ["/", "/biology", "/biology/verify", ...(firstId ? [`/biology/p/${firstId}`] : [])]) {
      await page.goto(BASE + p, { waitUntil: "networkidle" });
      const overflow = await page.evaluate(() => document.documentElement.scrollWidth - window.innerWidth);
      ok(`${label} ${p}: no horizontal scroll`, overflow <= 0, `${overflow}px`);
    }

    // listing: empty state, or the search and filters narrow the rows
    await page.goto(BASE + "/biology", { waitUntil: "networkidle" });
    const rows = await page.locator("a.phys-row").count();
    if (rows === 0) ok(`${label} listing: empty catalogue says so`, await page.getByText("No biology problem yet.").isVisible());
    else {
      await page.fill('input[aria-label="Search biology problems"]', "zzzz-no-match-zzzz");
      ok(`${label} listing: a search with no match shows the empty result`, (await page.locator("a.phys-row").count()) === 0 && await page.getByText("Nothing matches.").isVisible());
      await page.getByRole("button", { name: "Clear the filters" }).click();
      ok(`${label} listing: clearing restores every row`, (await page.locator("a.phys-row").count()) === rows);
    }

    // home page: the three cards sit side by side on a desktop, one above the other on a phone, and link where they say
    if (CARDS) {
      await page.goto(BASE + "/", { waitUntil: "networkidle" });
      const boxes = await page.locator(".domains .domain").evaluateAll((els) => els.map((e) => { const r = e.getBoundingClientRect(); return [r.x, r.y]; }));
      ok(`${label} home: three domain cards`, boxes.length === 3);
      ok(`${label} home: cards ${label === "phone" ? "stacked" : "side by side"}`, label === "phone"
        ? boxes.every((b, i) => i === 0 || (b[0] === boxes[0][0] && b[1] > boxes[i - 1][1]))
        : boxes.every((b, i) => i === 0 || (b[1] === boxes[0][1] && b[0] > boxes[i - 1][0])));
      ok(`${label} home: the cards link to the list, /physics and /biology`, (await page.locator(".domain.math").getAttribute("href")) === "/#problems" &&
        (await page.locator(".domain.phys").getAttribute("href")) === "/physics" && (await page.locator(".domain.bio").getAttribute("href")) === "/biology");
      await page.locator(".domain.bio").click();
      await page.waitForURL(/\/biology$/);
      ok(`${label} home: the biology card opens the section`, new URL(page.url()).pathname === "/biology");
    }
    ok(`${label}: no page errors`, errors.length === 0, errors.join(" | "));
    await ctx.close();
  }
  await browser.close();
}
console.log(failures ? `${failures} failed` : "all passed");
process.exit(failures ? 1 : 0);
