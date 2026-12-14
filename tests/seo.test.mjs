// Search-engine helpers (lib/seocore.ts): sitemap index and children, JSON-LD, problem descriptions. No network.
// Run: node --experimental-strip-types --no-warnings --test tests/seo.test.mjs   (Node 22.6+)
import assert from "node:assert/strict";
import test from "node:test";

import { readFileSync, readdirSync } from "node:fs";

const { SITEMAP_CHUNK, xmlEscape, sitemapDate, urlsetXml, sitemapIndexXml, sitemapNames, problemSlice, jsonLd, clip, problemDescription, physicsDescription, biologyDescription, breadcrumbList, profileSitemapEntries, profilePageLd } =
  await import("../lib/seocore.ts");
const { keyFromFiles, locs, payloads, INDEXNOW_CHUNK } = await import("../scripts/indexnow.mjs");
const source = (path) => readFileSync(new URL(`../${path}`, import.meta.url), "utf8");

test("the sitemap index covers every problem, 10,000 per child, past the 50,000-URL limit of one file", () => {
  assert.equal(SITEMAP_CHUNK, 10_000);
  assert.deepEqual(sitemapNames(55_834), ["pages", "problems-1", "problems-2", "problems-3", "problems-4", "problems-5", "problems-6"]);
  assert.deepEqual(sitemapNames(20_000), ["pages", "problems-1", "problems-2"]);
  assert.deepEqual(sitemapNames(0), ["pages", "problems-1"]);
  const n = 55_834;
  const slices = sitemapNames(n).slice(1).map((name) => problemSlice(name, n));
  assert.deepEqual(slices[0], [0, 10_000]);
  assert.deepEqual(slices.at(-1), [50_000, n]);
  assert.equal(slices.reduce((k, [a, b]) => k + (b - a), 0), n, "every problem in exactly one child");
  for (let i = 1; i < slices.length; i++) assert.equal(slices[i][0], slices[i - 1][1], "no gap, no overlap");
});

test("unknown child sitemaps are refused", () => {
  for (const name of ["problems-0", "problems-7", "problems-01", "problems-x", "problems-", "pages2", "../etc", "problems-99999"]) {
    assert.equal(problemSlice(name, 55_834), null, name);
  }
  assert.deepEqual(problemSlice("problems-1", 0), [0, 0]);
});

test("sitemap XML escapes URLs and writes only what is known", () => {
  const xml = urlsetXml([
    { url: "https://lefttosolve.com/p/a'b&c<d>", priority: 0.7 },
    { url: "https://lefttosolve.com/news/x", lastmod: "2026-12-01", changefreq: "daily", priority: 1 },
  ]);
  assert.match(xml, /^<\?xml version="1.0" encoding="UTF-8"\?>\n<urlset xmlns="http:\/\/www.sitemaps.org\/schemas\/sitemap\/0.9">/);
  assert.ok(xml.includes("<loc>https://lefttosolve.com/p/a&apos;b&amp;c&lt;d&gt;</loc><priority>0.7</priority></url>"));
  assert.ok(xml.includes("<lastmod>2026-12-01</lastmod><changefreq>daily</changefreq><priority>1.0</priority>"));
  assert.equal((xml.match(/<url>/g) ?? []).length, 2);
  assert.ok(!xml.includes("undefined"));
  const index = sitemapIndexXml([{ url: "https://lefttosolve.com/sitemaps/pages.xml" }, { url: "https://lefttosolve.com/sitemaps/problems-1.xml", lastmod: "2026-12-06" }]);
  assert.match(index, /<sitemapindex xmlns="http:\/\/www.sitemaps.org\/schemas\/sitemap\/0.9">/);
  assert.ok(index.includes("<sitemap><loc>https://lefttosolve.com/sitemaps/pages.xml</loc></sitemap>"));
  assert.ok(index.includes("<lastmod>2026-12-06</lastmod>"));
  assert.equal(xmlEscape(`<&>"'`), "&lt;&amp;&gt;&quot;&apos;");
});

test("lastmod only from a real date", () => {
  assert.equal(sitemapDate("2026-11-28"), "2026-11-28");
  assert.equal(sitemapDate("2026-11-28T10:00:00Z"), "2026-11-28");
  for (const bad of ["", undefined, null, "soon", "28/11/2026"]) assert.equal(sitemapDate(bad), undefined, String(bad));
});

test("JSON-LD cannot close its script element", () => {
  const out = jsonLd({ name: "</script><script>alert(1)</script>" });
  assert.ok(!out.includes("<"));
  assert.equal(JSON.parse(out).name, "</script><script>alert(1)</script>", "still the same data");
});

test("problem descriptions: kind and source first, statement after, clipped on a word", () => {
  const p = { kind: "open", source: "Erdős Problems", fields: ["number theory", "combinatorics", "extra"], title: "Erdős Problem 1" };
  const d = problemDescription(p, "Let A be a set of n positive integers such that all subset sums are distinct. Is it true that the largest element of A is at least c 2ⁿ for some constant c > 0? This has been open for decades.");
  assert.ok(d.startsWith("Open problem, stated in Lean 4 (Erdős Problems; number theory; combinatorics). Let A be"), d);
  assert.ok(d.length <= 160, String(d.length));
  assert.ok(d.endsWith("…"));
  assert.ok(!/\s…$/.test(d));
  assert.equal(problemDescription({ ...p, kind: "unformalized", fields: [] }, ""), "Open problem (Erdős Problems). Erdős Problem 1", "title when there is no statement");
  assert.ok(problemDescription({ ...p, kind: "known" }, "x").startsWith("Known result to formalize in Lean 4"));
  // a known result only because a solution was announced (status_overrides "claimed") is not described as settled
  assert.ok(problemDescription({ ...p, kind: "known", claim: { silent: false } }, "x").startsWith("Problem with an announced, unverified solution"));
  assert.ok(problemDescription({ ...p, kind: "known", claim: { silent: true } }, "x").startsWith("Known result to formalize in Lean 4"));
  assert.ok(problemDescription({ ...p, kind: "open", claim: { silent: false } }, "x").startsWith("Open problem, stated in Lean 4"));
  assert.equal(clip("short", 10), "short");
  assert.equal(clip("a".repeat(20), 10), "a".repeat(9) + "…", "no space to cut on");
});

test("breadcrumbs: positions from 1, the last crumb without a link", () => {
  const b = breadcrumbList([{ name: "Left to Solve", url: "https://lefttosolve.com" }, { name: "OEIS", url: "https://lefttosolve.com/programs/OEIS" }, { name: "A conjecture" }]);
  assert.equal(b["@type"], "BreadcrumbList");
  assert.deepEqual(b.itemListElement.map((x) => x.position), [1, 2, 3]);
  assert.equal(b.itemListElement[1].item, "https://lefttosolve.com/programs/OEIS");
  assert.ok(!("item" in b.itemListElement[2]));
});

test("physics problem descriptions: status, fields and contract first, then the statement, at most 160 characters", () => {
  const p = { status: "open", verify: "lean", fields: ["quantum field theory", "statistical mechanics", "optics"], title: "Mass gap" };
  const d = physicsDescription(p, "Prove that the theory has a positive mass gap. ".repeat(6));
  assert.ok(d.startsWith("Open physics problem (quantum field theory; statistical mechanics), checked by a Lean proof. Prove that"), d);
  assert.ok(d.length <= 160, String(d.length));
  assert.equal(physicsDescription({ ...p, status: "settled", verify: "other", fields: [] }, ""), "Settled physics problem. Mass gap", "title when there is no statement");
  assert.ok(physicsDescription({ ...p, status: "weird", verify: "certified" }, "x").startsWith("Physics problem (quantum field theory; statistical mechanics), checked by a certified computation."));
});

test("biology problem descriptions: the same shape as physics, with the biology status phrase", () => {
  const p = { status: "open", verify: "certified", fields: ["Phylogenetics", "Combinatorics", "Probability"], title: "Diameter" };
  const d = biologyDescription(p, "Determine the diameter of the graph. ".repeat(6));
  assert.ok(d.startsWith("Open biology problem (Phylogenetics; Combinatorics), checked by a certified computation. Determine"), d);
  assert.ok(d.length <= 160, String(d.length));
  assert.equal(biologyDescription({ ...p, status: "settled", verify: "other", fields: [] }, ""), "Settled biology problem. Diameter");
  assert.ok(biologyDescription({ ...p, status: "weird", verify: "lean" }, "x").startsWith("Biology problem (Phylogenetics; Combinatorics), checked by a Lean proof."));
});

test("a description cut right after a separator does not end in \"·…\"", () => {
  // /p/oeis-a380711 (12 Dec): "… for n >= 0. ·…"
  const d = clip("Conjecture: a(n) == binomial(3n-1,n)/(3n-1) (mod 2) for n >= 0. · Another remark that goes on", 70);
  assert.ok(d.endsWith("0…"), d);
  assert.equal(clip("aaaa bbbb | cccc dddd", 12), "aaaa bbbb…");
});

test("profiles sitemap: contributors with something on record, most points first, each handle once", () => {
  const rows = [
    { handle: "low", points: 5, solved: 1 },
    { handle: "Top", points: 900, solved: 12 },
    { handle: "top", points: 10 }, // the same GitHub login in another case: listed once, under the higher score
    { handle: "nothing", points: 0, solved: 0, disproofs: 0, claims: 0 },
    { handle: "taker", points: 0, claims: 3 },
    { handle: "-bad", points: 50 },
    { handle: "a/b", points: 50 },
    { handle: null, points: 50 },
    { handle: "x".repeat(40), points: 50 },
  ];
  const e = profileSitemapEntries("https://lefttosolve.com", rows);
  assert.deepEqual(e.map((x) => x.url), ["https://lefttosolve.com/a/Top", "https://lefttosolve.com/a/low", "https://lefttosolve.com/a/taker"]);
  assert.ok(e.every((x) => x.priority === 0.4 && x.changefreq === "daily"));
  assert.equal(profileSitemapEntries("https://lefttosolve.com", rows, 1).length, 1, "capped");
  assert.deepEqual(profileSitemapEntries("https://lefttosolve.com", []), []);
});

test("the sitemap index lists the profiles; /propose (a 308 to /submit) is not listed once Submit is on", () => {
  const sm = source("lib/sitemaps.ts");
  assert.match(sm, /return \[pages, "profiles", \.\.\.problems\]/);
  assert.match(sm, /if \(name === "profiles"\) return profileEntries\(\);/);
  assert.match(sm, /getLeaderboard2\(\)\.catch\(/, "a leaderboard outage leaves the file empty, never a 500");
  assert.match(sm, /\(SUBMIT_ENABLED \? \["submit", "proposed"\] : \["propose"\]\)/);
  assert.ok(!/"status", "propose"/.test(sm));
  assert.match(source("app/propose/page.tsx"), /if \(SUBMIT_ENABLED\) permanentRedirect\("\/submit"\)/, "the redirect this relies on");
  assert.match(source("app/sitemaps/[file]/route.ts"), /await childSitemap\(/);
});

test("profile JSON-LD: a ProfilePage about the contributor, with only what the page shows", () => {
  const ld = profilePageLd("https://lefttosolve.com", "Ada", { points: 1234, solutions: [{}, {}], firstSeen: "2026-11-20T10:00:00Z" });
  const [crumbs, page] = ld["@graph"];
  assert.equal(crumbs["@type"], "BreadcrumbList");
  assert.equal(crumbs.itemListElement[1].item, "https://lefttosolve.com/contributors");
  assert.equal(page["@type"], "ProfilePage");
  assert.equal(page.url, "https://lefttosolve.com/a/Ada");
  assert.equal(page.dateCreated, "2026-11-20");
  assert.equal(page.mainEntity["@type"], "Person");
  assert.equal(page.mainEntity.name, "@Ada");
  assert.equal(page.mainEntity.interactionStatistic.userInteractionCount, 2);
  assert.equal(page.mainEntity.description, "1,234 points on Left to Solve");
  const bare = profilePageLd("https://lefttosolve.com", "b", { points: 0, solutions: [], firstSeen: null })["@graph"][1];
  assert.ok(!("dateCreated" in bare) && !("interactionStatistic" in bare.mainEntity) && !("description" in bare.mainEntity));
  assert.ok(!jsonLd(ld).includes("undefined"));
  const page2 = source("app/a/[handle]/page.tsx");
  assert.match(page2, /hasActivity\(p\) \? jsonLd\(profilePageLd\(SITE, h, p!\)\) : null/);
  assert.match(page2, /<script type="application\/ld\+json" dangerouslySetInnerHTML=\{\{ __html: ld \}\} \/>/);
});

test("the Worker keeps machine answers out of the index: the API, agent briefs and receipts (/r/<seq>)", () => {
  const m = /const NOINDEX = (\/.+\/);\n/.exec(source("worker/entry.ts"));
  assert.ok(m, "NOINDEX in worker/entry.ts");
  const NOINDEX = new Function(`return ${m[1]}`)();
  for (const p of ["/api/stats", "/r/12", "/join.txt", "/p/X/agent.txt", "/physics/p/X/agent.txt", "/biology/p/X/agent.txt"]) assert.ok(NOINDEX.test(p), p);
  for (const p of ["/", "/p/X", "/a/Ada", "/r", "/robots.txt", "/sitemap.xml", "/sitemaps/pages.xml", "/biology/p/X", "/review", "/rss"]) assert.ok(!NOINDEX.test(p), p);
});

test("robots.txt lets search engines in and points to the sitemap index", () => {
  const r = source("app/robots.ts");
  assert.match(r, /userAgent: "\*", allow: "\/"/);
  assert.match(r, /sitemap: `\$\{SITE\}\/sitemap\.xml`/);
  // only the agents' desk and the verdict webhook are closed to crawlers: never a page
  const dis = /disallow: \[([^\]]*)\]/.exec(r)[1].split(",").map((x) => x.trim().replace(/"/g, ""));
  assert.deepEqual(dis, ["/api/desk/", "/api/verdict"]);
});

test("IndexNow: the key file, the sitemap's URLs, 10,000 per request, own host only", () => {
  const key = keyFromFiles(readdirSync(new URL("../public/", import.meta.url)));
  assert.match(key, /^[0-9a-f]{8,128}$/);
  assert.equal(source(`public/${key}.txt`).trim(), key, "the key file holds the key");
  assert.throws(() => keyFromFiles(["a.txt", "llms.txt"]));
  assert.throws(() => keyFromFiles(["0123456789abcdef.txt", "fedcba9876543210.txt"]));
  assert.deepEqual(locs(sitemapIndexXml([{ url: "https://lefttosolve.com/sitemaps/pages.xml" }])), ["https://lefttosolve.com/sitemaps/pages.xml"]);
  assert.deepEqual(locs(urlsetXml([{ url: "https://lefttosolve.com/p/a&b" }])), ["https://lefttosolve.com/p/a&b"], "unescaped");
  assert.equal(INDEXNOW_CHUNK, 10_000);
  const urls = Array.from({ length: 25 }, (_, i) => `https://lefttosolve.com/p/${i}`);
  const out = payloads([...urls, urls[0], "https://www.lefttosolve.com/x", "http://lefttosolve.com/y", "https://evil.example/z", "not a url"], "https://lefttosolve.com", key, 10);
  assert.deepEqual(out.map((b) => b.urlList.length), [10, 10, 5]);
  assert.deepEqual(out.flatMap((b) => b.urlList), urls, "each once, in order, nothing from another host");
  assert.deepEqual(Object.keys(out[0]).sort(), ["host", "key", "keyLocation", "urlList"]);
  assert.equal(out[0].host, "lefttosolve.com");
  assert.equal(out[0].keyLocation, `https://lefttosolve.com/${key}.txt`);
  assert.deepEqual(payloads([], "https://lefttosolve.com", key), []);
});
