/**
 * Search-engine helpers with no imports: sitemap XML, JSON-LD, problem-page descriptions. Pure functions, so
 * tests/seo.test.mjs runs them under plain Node (--experimental-strip-types) without the app's path aliases.
 */

export type SitemapEntry = { url: string; lastmod?: string; changefreq?: string; priority?: number };

/** Problem URLs per child sitemap. The protocol allows 50,000 (and 50 MB); smaller files render faster on a Worker. */
export const SITEMAP_CHUNK = 10_000;

const XML_ESCAPES: Record<string, string> = { "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&apos;" };
export const xmlEscape = (s: string) => s.replace(/[&<>"']/g, (c) => XML_ESCAPES[c]);

/** A date the sitemap protocol accepts (W3C datetime, YYYY-MM-DD here), or undefined when there is none. */
export function sitemapDate(raw: string | undefined | null): string | undefined {
  const m = /^(\d{4}-\d{2}-\d{2})/.exec(raw ?? "");
  return m && !Number.isNaN(Date.parse(m[1])) ? m[1] : undefined;
}

export function urlsetXml(entries: SitemapEntry[]): string {
  const rows = entries.map((e) => {
    let row = `<url><loc>${xmlEscape(e.url)}</loc>`;
    if (e.lastmod) row += `<lastmod>${xmlEscape(e.lastmod)}</lastmod>`;
    if (e.changefreq) row += `<changefreq>${e.changefreq}</changefreq>`;
    if (e.priority !== undefined) row += `<priority>${e.priority.toFixed(1)}</priority>`;
    return row + "</url>";
  });
  return `<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n${rows.join("\n")}\n</urlset>\n`;
}

export function sitemapIndexXml(sitemaps: { url: string; lastmod?: string }[]): string {
  const rows = sitemaps.map((s) => `<sitemap><loc>${xmlEscape(s.url)}</loc>${s.lastmod ? `<lastmod>${xmlEscape(s.lastmod)}</lastmod>` : ""}</sitemap>`);
  return `<?xml version="1.0" encoding="UTF-8"?>\n<sitemapindex xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n${rows.join("\n")}\n</sitemapindex>\n`;
}

/** Names of the child sitemaps: "pages" (every page but the problems), then problems-1 … problems-N. */
export function sitemapNames(problemCount: number, chunk = SITEMAP_CHUNK): string[] {
  const n = Math.max(1, Math.ceil(problemCount / chunk));
  return ["pages", ...Array.from({ length: n }, (_, i) => `problems-${i + 1}`)];
}

/** The 0-based slice [start, end) of the ordered problem list that child sitemap `name` holds, or null for no such file. */
export function problemSlice(name: string, problemCount: number, chunk = SITEMAP_CHUNK): [number, number] | null {
  const m = /^problems-([1-9]\d{0,3})$/.exec(name);
  if (!m) return null;
  const start = (Number(m[1]) - 1) * chunk;
  if (start >= problemCount && !(start === 0 && problemCount === 0)) return null;
  return [start, Math.min(problemCount, start + chunk)];
}

/**
 * JSON for a <script type="application/ld+json">: every "<" is written as its JSON escape (backslash, u003c), so a
 * title such as "</script>" (titles come from Wikipedia, MathOverflow, …) can never close the script element.
 */
export function jsonLd(data: unknown): string {
  return JSON.stringify(data).replace(/</g, "\\u003c");
}

/** Text cut to at most `max` characters, on a word boundary when there is one near the end, with an ellipsis. */
export function clip(text: string, max: number): string {
  const t = text.replace(/\s+/g, " ").trim();
  if (t.length <= max) return t;
  const cut = t.slice(0, max - 1);
  const space = cut.lastIndexOf(" ");
  // "·" and "|" too: a statement joined from parts (" · ") cut right after a separator read "… n >= 0. ·…" in results.
  return (space > max * 0.6 ? cut.slice(0, space) : cut).replace(/[\s,;:.·•|–—-]+$/, "") + "…";
}

const KIND_PHRASE: Record<string, string> = {
  open: "Open problem, stated in Lean 4",
  known: "Known result to formalize in Lean 4",
  warmup: "Lean 4 warm-up exercise",
  unformalized: "Open problem",
  step: "Step of a reduction",
};

/**
 * The meta description of a problem page: what it is and where it comes from, then the statement in plain text.
 * "Open problem, stated in Lean 4 (Erdős Problems; number theory). Let A be …" — unique per problem, and still
 * informative when the statement is short or missing (Lean source as the statement is not readable in a snippet).
 */
export function problemDescription(p: { kind: string; source: string; fields: string[]; title: string; claim?: { silent?: boolean } | null }, statement: string, max = 160): string {
  const where = [p.source, ...p.fields.slice(0, 2)].filter(Boolean).join("; ");
  // a known result only because a solution was announced (not verified): not described as settled
  const phrase = p.kind === "known" && p.claim && !p.claim.silent ? "Problem with an announced, unverified solution" : KIND_PHRASE[p.kind] ?? "Problem";
  const head = `${phrase}${where ? ` (${where})` : ""}.`;
  const body = statement.trim() || p.title;
  return clip(`${head} ${body}`, max);
}

export type Crumb = { name: string; url?: string };

export function breadcrumbList(crumbs: Crumb[]) {
  return {
    "@type": "BreadcrumbList",
    itemListElement: crumbs.map((c, i) => ({ "@type": "ListItem", position: i + 1, name: c.name, ...(c.url ? { item: c.url } : {}) })),
  };
}

const PHYSICS_STATUS_PHRASE: Record<string, string> = {
  open: "Open physics problem",
  settled: "Settled physics problem",
  flagged: "Physics problem, flagged by review",
};

/** How each verification contract (lib/physics-core.ts VERIFY) checks a result, as a phrase. */
const PHYSICS_CONTRACT_PHRASE: Record<string, string> = {
  lean: "a Lean proof",
  certified: "a certified computation",
  reproducible: "a reproducible computation",
  review: "a reviewed argument",
};

/**
 * The meta description of a physics problem page (/physics/p/<id>): status, fields and verification contract, then the
 * statement in plain text. "Open physics problem (quantum field theory; statistical mechanics), checked by a Lean proof. …"
 */
export function physicsDescription(p: { status: string; verify: string; fields: string[]; title: string }, statement: string, max = 160): string {
  const where = p.fields.slice(0, 2).filter(Boolean).join("; ");
  const contract = PHYSICS_CONTRACT_PHRASE[p.verify];
  const head = `${PHYSICS_STATUS_PHRASE[p.status] ?? "Physics problem"}${where ? ` (${where})` : ""}${contract ? `, checked by ${contract}` : ""}.`;
  return clip(`${head} ${statement.trim() || p.title}`, max);
}

const BIOLOGY_STATUS_PHRASE: Record<string, string> = {
  open: "Open biology problem",
  settled: "Settled biology problem",
  flagged: "Biology problem, flagged by review",
};

/** The meta description of a biology problem page (/biology/p/<id>), as physicsDescription: status, fields and
 * verification contract (lib/biology-core.ts VERIFY, the same contracts), then the statement in plain text. */
export function biologyDescription(p: { status: string; verify: string; fields: string[]; title: string }, statement: string, max = 160): string {
  const where = p.fields.slice(0, 2).filter(Boolean).join("; ");
  const contract = PHYSICS_CONTRACT_PHRASE[p.verify];
  const head = `${BIOLOGY_STATUS_PHRASE[p.status] ?? "Biology problem"}${where ? ` (${where})` : ""}${contract ? `, checked by ${contract}` : ""}.`;
  return clip(`${head} ${statement.trim() || p.title}`, max);
}

/** A contributor handle as /a/<handle> accepts it (app/a/[handle]/page.tsx HANDLE): a GitHub login. */
const PROFILE_HANDLE = /^[A-Za-z0-9](?:[A-Za-z0-9-]{0,38})$/;

/** What the profiles sitemap needs of a leaderboard row (lib/db.ts Leader2). */
export type BoardRowLike = { handle: string | null | undefined; points?: number | null; solved?: number | null; disproofs?: number | null; claims?: number | null };

/**
 * The /sitemaps/profiles.xml entries: one /a/<handle> per contributor with something on record (points, a proof, a
 * refutation or a problem taken), most points first, each handle once whatever its case, at most `max` (the protocol's
 * 50,000). A handle with nothing on record is left out: its page is noindex (lib/handle.ts profileIndexable).
 */
export function profileSitemapEntries(site: string, rows: BoardRowLike[], max = 50_000): SitemapEntry[] {
  const seen = new Set<string>();
  const n = (x: number | null | undefined) => (typeof x === "number" && Number.isFinite(x) ? x : 0);
  return rows
    .filter((r) => typeof r.handle === "string" && PROFILE_HANDLE.test(r.handle) && (n(r.points) > 0 || n(r.solved) > 0 || n(r.disproofs) > 0 || n(r.claims) > 0))
    .sort((a, b) => n(b.points) - n(a.points) || n(b.solved) - n(a.solved) || (a.handle! < b.handle! ? -1 : a.handle! > b.handle! ? 1 : 0))
    .filter((r) => { const k = r.handle!.toLowerCase(); if (seen.has(k)) return false; seen.add(k); return true; })
    .slice(0, max)
    .map((r) => ({ url: `${site}/a/${encodeURIComponent(r.handle!)}`, changefreq: "daily", priority: 0.4 }));
}

/**
 * JSON-LD of a contributor's page (/a/<handle>): a schema.org ProfilePage about the contributor. Only facts the page
 * shows: the handle, its points and proofs, and when it was first seen.
 */
export function profilePageLd(site: string, handle: string, p: { points?: number | null; solutions?: unknown[] | null; firstSeen?: string | null }) {
  const url = `${site}/a/${encodeURIComponent(handle)}`;
  const first = sitemapDate(p.firstSeen);
  const proofs = Array.isArray(p.solutions) ? p.solutions.length : 0;
  return {
    "@context": "https://schema.org",
    "@graph": [
      breadcrumbList([{ name: "Left to Solve", url: site }, { name: "Contributors", url: `${site}/contributors` }, { name: `@${handle}` }]),
      {
        "@type": "ProfilePage", "@id": url, url, name: `@${handle} · Left to Solve`, isPartOf: { "@id": `${site}/#website` },
        ...(first ? { dateCreated: first } : {}),
        mainEntity: {
          "@type": "Person", name: `@${handle}`, alternateName: handle, identifier: handle, url,
          ...(proofs > 0 ? { interactionStatistic: { "@type": "InteractionCounter", interactionType: "https://schema.org/CreateAction", userInteractionCount: proofs } } : {}),
          ...(typeof p.points === "number" && p.points > 0 ? { description: `${p.points.toLocaleString("en-US")} points on Left to Solve` } : {}),
        },
      },
    ],
  };
}
