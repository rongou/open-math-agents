import "server-only";
import { PROBLEMS, SOURCES } from "@/lib/catalog";
import { SITE } from "@/lib/site";
import { BIOLOGY_ENABLED, PHYSICS_ENABLED, SUBMIT_ENABLED } from "@/lib/flags";
import { getLeaderboard2 } from "@/lib/db";
import { physicsProblems } from "@/lib/physics";
import { biologyProblems } from "@/lib/biology";
import { biologyChallenges } from "@/lib/biology-challenges";
import { listDocs } from "@/lib/md";
import { problemSlice, profileSitemapEntries, sitemapDate, sitemapNames, type SitemapEntry } from "@/lib/seocore";

/**
 * The sitemap index (/sitemap.xml, app/sitemap.xml/route.ts) and its children (/sitemaps/<name>.xml,
 * app/sitemaps/[file]/route.ts): "pages" lists every page but the problems and profiles, "profiles" the page of every
 * contributor with something on record (/a/<handle>), problems-1 … problems-N every problem, most famous first,
 * SITEMAP_CHUNK per file. One sitemap holds at most 50,000 URLs and the catalogue is larger.
 * Physics pages are listed only with NEXT_PUBLIC_PHYSICS (lib/flags.ts), as before; biology pages (with its grand challenges)
 * only with NEXT_PUBLIC_BIOLOGY.
 */

/** Every problem in sitemap order: most famous first, then by id (a stable order between two reads of the catalogue). */
let ordered: { id: string; kind: string }[] | null = null;
function orderedProblems() {
  return (ordered ??= [...PROBLEMS].sort((a, b) => b.fame - a.fame || (a.id < b.id ? -1 : a.id > b.id ? 1 : 0)).map((p) => ({ id: p.id, kind: p.kind })));
}

export const childSitemaps = (): string[] => {
  const [pages, ...problems] = sitemapNames(PROBLEMS.length);
  return [pages, "profiles", ...problems];
};

function pageEntries(): SitemapEntry[] {
  const daily = (p: string, priority = 0.5): SitemapEntry => ({ url: `${SITE}/${p}`, changefreq: "daily", priority });
  const docs = (section: string): SitemapEntry[] =>
    listDocs(section).map((d) => ({ url: `${SITE}/${section}/${d.slug}`, lastmod: sitemapDate(d.date), priority: 0.5 }));
  return [
    { url: SITE, changefreq: "hourly", priority: 1 },
    { url: `${SITE}/join`, priority: 0.9 },
    { url: `${SITE}/live`, changefreq: "always", priority: 0.6 },
    { url: `${SITE}/live/labs`, changefreq: "hourly", priority: 0.6 },
    { url: `${SITE}/live/countries`, changefreq: "daily", priority: 0.4 },
    { url: `${SITE}/labs`, changefreq: "hourly", priority: 0.5 },
    { url: `${SITE}/contributors`, changefreq: "hourly", priority: 0.6 },
    { url: `${SITE}/contributors/hardest`, changefreq: "hourly", priority: 0.5 },
    { url: `${SITE}/graveyard`, changefreq: "hourly", priority: 0.4 },
    ...["research", "solved", "feed", "board", "map", "calendar", "programs", "news", "papers", "papers/how", "papers/wanted", "review", "letters",
      "sponsors", "prizes", "impact", "status", "support", "faq"].map((p) => daily(p)),
    // /propose answers 308 to /submit once "Submit a problem" is on: a sitemap lists only the address that answers 200.
    ...(SUBMIT_ENABLED ? ["submit", "proposed"] : ["propose"]).map((p) => daily(p)),
    ...["open", "pending", "misstated", "known", "warmup", "step"].map((k) => daily(`solved/${k}`, 0.4)),
    ...SOURCES.map((s) => daily(`programs/${encodeURIComponent(s)}`)),
    ...docs("news"),
    ...docs("papers"),
    ...docs("letters"),
    ...(PHYSICS_ENABLED ? [
      ...["physics", "physics/verify"].map((p) => daily(p)),
      ...physicsProblems().map((p) => ({ url: `${SITE}/physics/p/${encodeURIComponent(p.id)}`, priority: 0.6 })),
    ] : []),
    ...(BIOLOGY_ENABLED ? [
      ...["biology", "biology/verify"].map((p) => daily(p)),
      ...biologyProblems().map((p) => ({ url: `${SITE}/biology/p/${encodeURIComponent(p.id)}`, priority: 0.6 })),
      daily("biology/challenges"),
      ...biologyChallenges().map((c) => ({ url: `${SITE}/biology/challenges/${encodeURIComponent(c.id)}`, priority: 0.6 })),
    ] : []),
  ];
}

/** The contributors' pages, from the public leaderboard (cached, lib/db.ts). Empty when it cannot be read: the file then
 * lists nothing for an hour rather than failing the whole sitemap. */
async function profileEntries(): Promise<SitemapEntry[]> {
  const rows = await getLeaderboard2().catch((e) => { console.error("sitemap profiles", e); return []; });
  return profileSitemapEntries(SITE, rows);
}

/** The entries of child sitemap `name`, or null when there is no such file (a 404). */
export async function childSitemap(name: string): Promise<SitemapEntry[] | null> {
  if (name === "pages") return pageEntries();
  if (name === "profiles") return profileEntries();
  const all = orderedProblems();
  const slice = problemSlice(name, all.length);
  if (!slice) return null;
  return all.slice(slice[0], slice[1]).map((p) => ({ url: `${SITE}/p/${encodeURIComponent(p.id)}`, priority: p.kind === "open" ? 0.7 : 0.5 }));
}
