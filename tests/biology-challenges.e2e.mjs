// Browser tests of the biology grand challenges (/biology/challenges and /biology/challenges/<id>). Run against a server
// built with or without the biology flag, as tests/biology.e2e.mjs:
//   BASE=http://localhost:3001 BIOLOGY=1 node tests/biology-challenges.e2e.mjs   (section on: hub, pages, links, layout)
//   BASE=http://localhost:3123 node tests/biology-challenges.e2e.mjs             (section off: every page is a 404, not in the sitemap)
import { createRequire } from "node:module";
import fs from "node:fs";
const { chromium } = createRequire(import.meta.url)("playwright");

const BASE = process.env.BASE ?? "http://localhost:3123";
const ON = process.env.BIOLOGY === "1";
let failures = 0;
const ok = (name, cond, extra = "") => { console.log(`${cond ? "PASS" : "FAIL"} ${name}${cond ? "" : " " + extra}`); failures += !cond; };
const status = async (p) => (await fetch(BASE + p, { redirect: "manual" })).status;
const text = async (p) => (await fetch(BASE + p)).text();

// the challenges as the repository holds them (the hub must show every one of them, the pages their problems)
const dir = new URL("../content/biology/challenges/", import.meta.url);
const challenges = fs.readdirSync(dir).filter((f) => f.endsWith(".json")).map((f) => JSON.parse(fs.readFileSync(new URL(f, dir), "utf8")));
ok("the repository has challenges to test", challenges.length > 0);
const first = challenges[0];

ok(`/biology/challenges is ${ON ? "200" : "404"}`, (await status("/biology/challenges")) === (ON ? 200 : 404));
ok(`/biology/challenges/${first.id} is ${ON ? "200" : "404"}`, (await status(`/biology/challenges/${first.id}`)) === (ON ? 200 : 404));
ok("unknown challenge is a 404", (await status("/biology/challenges/no-such-challenge-here")) === 404);

const index = await text("/sitemap.xml");
const sitemap = index + await text("/sitemaps/pages.xml");
ok(`sitemap ${ON ? "lists" : "omits"} the challenges hub`, sitemap.includes("/biology/challenges</loc>") === ON);
ok(`sitemap ${ON ? "lists" : "omits"} every challenge page`, challenges.every((c) => sitemap.includes(`/biology/challenges/${c.id}</loc>`) === ON));

if (ON) {
  const hub = await text("/biology/challenges");
  ok("hub: a card per challenge, linking to its page", challenges.every((c) => hub.includes(`href="/biology/challenges/${c.id}"`)));
  ok("hub: never claims a cure", !/\bcures?\b|\bwill (end|defeat|eliminate)\b/i.test(hub.replace(/<script[\s\S]*?<\/script>/g, "")));
  const bio = await text("/biology");
  ok("/biology links to the challenges hub", bio.includes('href="/biology/challenges"'));
  // the diseases come first (one card per challenge, each with its own agent prompt), the list of all problems after
  ok("/biology: the diseases come before the list of problems", bio.indexOf('id="challenges"') > 0 && bio.indexOf('id="challenges"') < bio.indexOf('id="problems"'));
  ok("/biology: a disease card per challenge, linking to its page", challenges.every((c) => bio.includes(`id="disease-${c.id}"`) && bio.includes(`href="/biology/challenges/${c.id}"`)));
  ok("/biology: each card points an agent at its challenge", challenges.every((c) => bio.includes(`tools/oma.sh next --kind biology --challenge ${c.id})`)));
  for (const c of challenges) {
    const page = await text(`/biology/challenges/${c.id}`);
    ok(`${c.id}: honest scope box with both halves`, page.includes('id="scope"') && page.includes("would not"));
    ok(`${c.id}: links every listed problem`, c.problems.every((id) => page.includes(`href="/biology/p/${id}"`)));
    ok(`${c.id}: lists every candidate as in review`, c.candidates.every((k) => page.includes(k.title.replace(/&/g, "&amp;"))) && (c.candidates.length === 0 || page.includes("In review")));
  }
  for (const id of new Set(challenges.flatMap((c) => c.problems))) ok(`linked problem ${id} exists`, (await status(`/biology/p/${id}`)) === 200);

  const pre = process.env.PW_CHROMIUM ?? "/opt/pw-browsers/chromium";
  const browser = await chromium.launch(fs.existsSync(pre) && fs.statSync(pre).isFile() ? { executablePath: pre } : {});
  for (const [label, viewport] of [["desktop", { width: 1000, height: 900 }], ["phone", { width: 390, height: 800 }]]) {
    const ctx = await browser.newContext({ viewport });
    const page = await ctx.newPage();
    const errors = [];
    page.on("pageerror", (e) => errors.push(e.message));
    for (const p of ["/biology/challenges", ...challenges.map((c) => `/biology/challenges/${c.id}`)]) {
      await page.goto(BASE + p, { waitUntil: "networkidle" });
      const overflow = await page.evaluate(() => document.documentElement.scrollWidth - window.innerWidth);
      ok(`${label} ${p}: no horizontal scroll`, overflow <= 0, `${overflow}px`);
    }
    // the hub shows one card per challenge; a card opens its page, whose problem rows open the problems
    await page.goto(BASE + "/biology/challenges", { waitUntil: "networkidle" });
    ok(`${label} hub: ${challenges.length} cards`, (await page.locator("a.chal-row").count()) === challenges.length);
    await page.locator(`a.chal-row[href="/biology/challenges/${first.id}"]`).click();
    await page.waitForURL(new RegExp(`/biology/challenges/${first.id}$`));
    ok(`${label} hub: a card opens its challenge`, new URL(page.url()).pathname === `/biology/challenges/${first.id}`);
    ok(`${label} challenge: one row per problem`, (await page.locator("#problems a.phys-row").count()) === first.problems.length);
    ok(`${label} challenge: the scope box is visible`, await page.locator("#scope").isVisible());
    if (first.problems.length) {
      await page.locator("#problems a.phys-row").first().click();
      await page.waitForURL(/\/biology\/p\//);
      ok(`${label} challenge: a problem row opens the problem`, new URL(page.url()).pathname === `/biology/p/${first.problems[0]}`);
    }
    // /biology: the card to the hub, outside the searchable list (which counts only problem rows)
    await page.goto(BASE + "/biology", { waitUntil: "networkidle" });
    ok(`${label} /biology: ${challenges.length} disease cards, the first visible without scrolling`,
      (await page.locator("#challenges article.dis").count()) === challenges.length &&
      (await page.locator("#challenges article.dis").first().evaluate((e) => e.getBoundingClientRect().top < window.innerHeight)));
    await page.locator('#challenges a[href="/biology/challenges"]').click();
    await page.waitForURL(/\/biology\/challenges$/);
    ok(`${label} /biology: the card opens the hub`, new URL(page.url()).pathname === "/biology/challenges");
    ok(`${label}: no page errors`, errors.length === 0, errors.join(" | "));
    await ctx.close();
  }
  await browser.close();
}
console.log(failures ? `${failures} failed` : "all passed");
process.exit(failures ? 1 : 0);
