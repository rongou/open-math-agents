import "server-only";
import { env } from "cloudflare:workers";
import { PROBLEMS, SETTLED, getFullMany, getProblem, settledEntry } from "@/lib/catalog";
import {
  closeness, erdosNumber, extractKeys, idCandidates, isClose, keyLabel, refPatterns, searchTerms, textWords, urlKeys, type Key, type Words,
} from "@/lib/dupes-core";
import type { Status } from "@/lib/proposals-core";
import type { D1, Proposal } from "@/lib/proposals";

/**
 * "Possible duplicates" on the owner's review page (app/owner/proposals): for each proposal, the catalogue problems
 * with the same identifier (OEIS, MathOverflow, arXiv, Erdős number, same link…) or a close statement, and the other
 * proposals that share a reference or read alike. Rules in lib/dupes-core.ts. Only hints: nothing is rejected or
 * changed here, and any error just leaves the block out.
 *
 * The catalogue part costs a few D1 reads (one scan of the references, three full-text queries), so it is kept 24 hours
 * in PROPOSALS_DB (table proposal_dupes) and at most COMPUTE_PER_RENDER proposals are checked per page view; the others
 * say "checking" until a reload. Proposals against proposals is computed in memory on every view.
 */

export type CatalogHit = { id: string; title: string; settled: boolean };
export type ExactHit = { key: Key; label: string; hits: CatalogHit[]; total: number };
export type CloseHit = { id: string; title: string; score: number };
export type CatalogDupes = { exact: ExactHit[]; close: CloseHit[] };
export type ProposalHit = { ref: string; title: string; status: Status; label: string | null; score: number | null };
/** catalog null: unknown; with checking, because it is not checked yet (over this view's budget), else it failed. */
export type Dupes = { catalog: CatalogDupes | null; checking: boolean; proposals: ProposalHit[] };

export const COMPUTE_PER_RENDER = 8;
const CACHE_HOURS = 24;
const SHOWN_PER_KEY = 3;
const CLOSE_SHOWN = 3;
const FTS_LIMIT = 15;
const MAX_PARAMS = 90;

const catalogDb = (): D1 | null => (env as unknown as { CATALOG?: D1 }).CATALOG ?? null;

const SCHEMA = [`CREATE TABLE IF NOT EXISTS proposal_dupes (ref TEXT PRIMARY KEY, data TEXT NOT NULL, at TEXT NOT NULL)`];
let ready: Promise<void> | null = null;
function schema(db: D1): Promise<void> {
  const p = ready ?? db.batch(SCHEMA.map((s) => db.prepare(s))).then(() => undefined, (e: unknown) => { ready = null; throw e; });
  ready = p;
  return p;
}

// ---------------------------------------------------------------------------------------------------------------
// The catalogue

const settledTitle = (id: string) => {
  const s = SETTLED.find((x) => x.id === id);
  return s?.problem?.title ?? s?.title ?? id;
};
function hitFor(id: string): CatalogHit | null {
  const p = getProblem(id);
  if (p) return { id, title: p.title, settled: false };
  return settledEntry(id) ? { id, title: settledTitle(id), settled: true } : null;
}

/** Catalogue problems sharing an identifier with the proposal: in memory first, then one scan of the references in D1. */
async function exactMatches(keys: Key[]): Promise<ExactHit[]> {
  const byKey = new Map<Key, Map<string, CatalogHit>>();
  const add = (k: Key, h: CatalogHit | null) => {
    if (!h) return;
    const m = byKey.get(k) ?? new Map<string, CatalogHit>();
    m.set(h.id, h);
    byKey.set(k, m);
  };
  const prefixes: [string, Key][] = [];
  const erdos = new Map<number, Key>();
  for (const k of keys) {
    const c = idCandidates(k);
    for (const id of c.exact) add(k, hitFor(id));
    for (const pre of c.prefixes) prefixes.push([pre, k]);
    const n = erdosNumber(k);
    if (n !== null) erdos.set(n, k);
  }
  if (prefixes.length || erdos.size) {
    for (const p of PROBLEMS) {
      if (p.erdos !== null && erdos.has(p.erdos)) add(erdos.get(p.erdos)!, { id: p.id, title: p.title, settled: false });
      for (const [pre, k] of prefixes) if (p.id.startsWith(pre)) add(k, { id: p.id, title: p.title, settled: false });
    }
    for (const s of SETTLED) {
      const e = s.problem?.erdos ?? null;
      if (e !== null && erdos.has(e)) add(erdos.get(e)!, { id: s.id, title: settledTitle(s.id), settled: true });
      for (const [pre, k] of prefixes) if (s.id.startsWith(pre)) add(k, { id: s.id, title: settledTitle(s.id), settled: true });
    }
  }

  // The references of the whole catalogue (~45k rows, about 0.2 s): each row found is checked again with urlKeys.
  const cat = catalogDb();
  const pats = keys.flatMap(refPatterns).slice(0, MAX_PARAMS);
  if (cat && pats.length) {
    const where = pats.map((p) => (p.op === "GLOB" ? "r GLOB ?" : "r LIKE ? ESCAPE '\\'")).join(" OR ");
    const rows = await cat.prepare(
      `SELECT id, r FROM (SELECT id, json_extract(data, '$.ref') AS r FROM problem WHERE part = 0 AND json_valid(data)) WHERE ${where} LIMIT 500`,
    ).bind(...pats.map((p) => p.pattern)).all<{ id: string; r: string | null }>();
    const wanted = new Set(keys);
    for (const row of rows.results) {
      if (!row.r) continue;
      for (const k of urlKeys(row.r)) if (wanted.has(k)) add(k, hitFor(row.id));
    }
  }

  const out: ExactHit[] = [];
  for (const k of keys) {
    const m = byKey.get(k);
    if (!m || m.size === 0) continue;
    // Settled first (the strongest hint), then main statements before their variants, shorter ids first.
    const hits = Array.from(m.values()).sort((a, b) =>
      Number(b.settled) - Number(a.settled) || Number(a.id.includes(".variants.")) - Number(b.id.includes(".variants.")) || a.id.length - b.id.length || (a.id < b.id ? -1 : 1));
    out.push({ key: k, label: keyLabel(k), hits: hits.slice(0, SHOWN_PER_KEY), total: hits.length });
  }
  return out;
}

/** Catalogue problems whose statement reads like the proposal's: full-text candidates, kept above the threshold. */
async function closeMatches(p: Pick<Proposal, "title" | "statement">, mine: Words, skip: Set<string>): Promise<CloseHit[]> {
  const cat = catalogDb();
  const terms = searchTerms(p.title, p.statement);
  if (!cat || terms.length === 0) return [];
  const titleTerms = searchTerms(p.title, "", 6);
  const quiet = <T,>(q: Promise<T[]>) => q.catch((e: unknown) => { console.error("dupes fts", e); return [] as T[]; });
  const core = (match: string) => quiet(cat.prepare("SELECT id FROM fts WHERE fts MATCH ? ORDER BY bm25(fts, 0.0, 4.0, 1.0, 2.0, 1.5), id LIMIT ?")
    .bind(match, FTS_LIMIT).all<{ id: string }>().then((r) => r.results.map((x) => x.id)));
  const [any, title, mo] = await Promise.all([
    core(terms.join(" OR ")),
    titleTerms.length ? core(titleTerms.join(" AND ")) : Promise.resolve([] as string[]),
    quiet(cat.prepare("SELECT rowid AS n FROM mo_fts WHERE mo_fts MATCH ? ORDER BY bm25(mo_fts, 4.0, 1.0, 1.5) LIMIT ?")
      .bind(terms.join(" OR "), FTS_LIMIT).all<{ n: number }>().then((r) => r.results.map((x) => `mo-${x.n}`))),
  ]);
  const ids = Array.from(new Set([...title, ...any, ...mo])).filter((id) => !skip.has(id) && getProblem(id));
  if (ids.length === 0) return [];
  const full = await getFullMany(ids);
  return full
    .map((f) => {
      const theirs = textWords(f.title, f.statement ?? "");
      const score = closeness(mine, theirs);
      return isClose(mine, theirs, score) ? { id: f.id, title: f.title, score: Math.round(score * 100) / 100 } : null;
    })
    .filter((x): x is CloseHit => x !== null)
    .sort((a, b) => b.score - a.score || (a.id < b.id ? -1 : 1))
    .slice(0, CLOSE_SHOWN);
}

async function catalogDupes(p: Proposal): Promise<CatalogDupes> {
  const exact = await exactMatches(extractKeys(p));
  const skip = new Set(exact.flatMap((e) => e.hits.map((h) => h.id)));
  const close = await closeMatches(p, textWords(p.title, p.statement), skip);
  return { exact, close };
}

/** The catalogue part for these proposals: from the 24-hour cache, else computed (at most `budget` of them). */
async function catalogFor(db: D1, items: Proposal[], budget: number, now: Date): Promise<{ found: Map<string, CatalogDupes>; failed: Set<string> }> {
  const out = new Map<string, CatalogDupes>();
  const failed = new Set<string>();
  await schema(db);
  const fresh = new Set<string>();
  const since = new Date(now.getTime() - CACHE_HOURS * 3600 * 1000).toISOString();
  const refs = items.map((p) => p.ref);
  for (let i = 0; i < refs.length; i += MAX_PARAMS) {
    const chunk = refs.slice(i, i + MAX_PARAMS);
    const r = await db.prepare(`SELECT ref, data, at FROM proposal_dupes WHERE ref IN (${chunk.map(() => "?").join(",")})`)
      .bind(...chunk).all<{ ref: string; data: string; at: string }>();
    for (const row of r.results) {
      try { out.set(row.ref, JSON.parse(row.data) as CatalogDupes); } catch { continue; }
      if (row.at > since) fresh.add(row.ref);
    }
  }
  // Never checked first, then the oldest results (a stale one is still shown until it is replaced).
  const todo = items.filter((p) => !fresh.has(p.ref)).sort((a, b) => Number(out.has(a.ref)) - Number(out.has(b.ref))).slice(0, budget);
  await Promise.all(todo.map(async (p) => {
    try {
      const d = await catalogDupes(p);
      out.set(p.ref, d);
      await db.prepare("INSERT OR REPLACE INTO proposal_dupes (ref, data, at) VALUES (?, ?, ?)").bind(p.ref, JSON.stringify(d), now.toISOString()).run();
    } catch (e) {
      failed.add(p.ref);
      console.error("dupes", p.ref, e);
    }
  }));
  return { found: out, failed };
}

// ---------------------------------------------------------------------------------------------------------------
// Other proposals

type Other = { ref: string; status: Status; title: string; keys: Set<Key>; words: Words };

/** Every proposal's text and links (never the email or the address hash), newest last. */
async function allProposals(db: D1): Promise<Other[]> {
  const r = await db.prepare("SELECT ref, status, title, statement, refs FROM proposal ORDER BY n LIMIT 2000")
    .all<{ ref: string; status: Status; title: string; statement: string; refs: string }>();
  return r.results.map((x) => {
    let references: string[] = [];
    try { const v = JSON.parse(x.refs); if (Array.isArray(v)) references = v.filter((s) => typeof s === "string"); } catch { /* none */ }
    return { ref: x.ref, status: x.status, title: x.title, keys: new Set(extractKeys({ references, statement: x.statement, title: x.title })), words: textWords(x.title, x.statement) };
  });
}

function proposalHits(me: Other, all: Other[]): ProposalHit[] {
  const out: ProposalHit[] = [];
  for (const o of all) {
    if (o.ref === me.ref) continue;
    const shared = Array.from(me.keys).find((k) => o.keys.has(k));
    if (shared) { out.push({ ref: o.ref, title: o.title, status: o.status, label: keyLabel(shared), score: null }); continue; }
    const score = closeness(me.words, o.words);
    if (isClose(me.words, o.words, score)) out.push({ ref: o.ref, title: o.title, status: o.status, label: null, score: Math.round(score * 100) / 100 });
  }
  return out.sort((a, b) => Number(b.label !== null) - Number(a.label !== null) || (b.score ?? 0) - (a.score ?? 0)).slice(0, 5);
}

/**
 * The hints for the proposals shown on one page view, by reference. Never throws: whatever fails is left out (an empty
 * map at worst, and the page shows no block).
 */
export async function duplicatesFor(db: D1, items: Proposal[], budget = COMPUTE_PER_RENDER, now = new Date()): Promise<Map<string, Dupes>> {
  const out = new Map<string, Dupes>();
  if (items.length === 0) return out;
  const [catalog, others] = await Promise.all([
    catalogFor(db, items, budget, now).catch((e: unknown) => { console.error("dupes catalog", e); return null; }),
    allProposals(db).catch((e: unknown) => { console.error("dupes proposals", e); return null; }),
  ]);
  if (!catalog && !others) return out;
  const byRef = new Map((others ?? []).map((o) => [o.ref, o]));
  for (const p of items) {
    try {
      const me = byRef.get(p.ref);
      const found = catalog?.found.get(p.ref) ?? null;
      out.set(p.ref, { catalog: found, checking: Boolean(catalog && !found && !catalog.failed.has(p.ref)), proposals: me && others ? proposalHits(me, others) : [] });
    } catch (e) {
      console.error("dupes", p.ref, e);
    }
  }
  return out;
}
