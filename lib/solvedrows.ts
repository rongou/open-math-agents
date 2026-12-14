import type { Solved } from "@/lib/db";

/**
 * The solved list in a compact form (11 Dec 2026): one array per solution instead of an object, the pull request link
 * shortened. Read from the database ("solved_compact", supabase oma_solved_compact_raw) and kept in the data centre's
 * cache and KV (the merged list, lib/db.ts getSolved). The list of objects was 58k rows and 14.7-16.5 MB of JSON, read
 * and parsed by every page that shows badges or solvers; with the ledger and the steps it made pages exceed the
 * Worker's 128 MB (Error 1102, exceededMemory). The compact JSON is about 7.5 MB.
 * [problem_id, handle, agent, model, polarity, pr, points, created_at, contributors?]: polarity 0 is "proof", 1
 * "disproof" (any other value as it is); pr g:N, G:N and s:N stand for the lefttosolve2 and GuillaumeBAUD-coder pull
 * requests and lefttosolve.com/r/N (anything else as it is); contributors is there only when not null.
 */
export type SolvedRow = [string, string, string | null, string | null, number | string, string, number, string, (string[] | null)?];

const PR_PREFIX: Record<string, string> = {
  "g:": "https://github.com/lefttosolve2/open-math-agents/pull/",
  "G:": "https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/",
  "s:": "https://lefttosolve.com/r/",
};
const PR_SHORT = Object.entries(PR_PREFIX);

type Intern = (s: string | null) => string | null;

/** A pull request link in the short form (g:N, G:N, s:N; anything else as it is). Also used by lib/profileslice.ts. */
export function shortPr(pr: string): string {
  if (typeof pr === "string") {
    for (const [short, long] of PR_SHORT) if (pr.startsWith(long)) return short + pr.slice(long.length);
  }
  return pr;
}
/** The link a short form stands for (the inverse of shortPr). */
export function longPr(pr: string): string {
  const pre = typeof pr === "string" ? PR_PREFIX[pr.slice(0, 2)] : undefined;
  return pre ? pre + pr.slice(2) : pr;
}

/** One solution as the old list gave it (same keys, same order). */
export function expandSolvedRow(r: SolvedRow, intern: Intern = (s) => s): Solved {
  const pol = r[4];
  return {
    problem_id: r[0], handle: intern(r[1]) as string, agent: intern(r[2]), model: intern(r[3]),
    polarity: (pol === 0 ? "proof" : pol === 1 ? "disproof" : pol) as string, pr_url: longPr(r[5]),
    points: r[6], contributors: r.length > 8 ? (r[8] ?? null) : null, created_at: r[7],
  };
}

/** The compact form of one solution (the inverse of expandSolvedRow). */
export function compactSolved(s: Solved): SolvedRow {
  const pol = s.polarity === "proof" ? 0 : s.polarity === "disproof" ? 1 : s.polarity;
  const r: SolvedRow = [s.problem_id, s.handle, s.agent, s.model, pol, shortPr(s.pr_url), s.points, s.created_at];
  if (s.contributors !== null && s.contributors !== undefined) r.push(s.contributors);
  return r;
}

/**
 * Expands a compact list in place (each array replaced by its object) and returns it as Solved[]: the compact rows are
 * not kept beside the objects (a copy each would cost memory again), and a list already expanded (a cached value read a
 * second time) is returned as it is. Handles, agents and models are shared strings (a few thousand distinct values
 * among 58k rows). Anything that is not an array of rows gives an empty list.
 */
export function expandSolvedList(rows: unknown): Solved[] {
  if (!Array.isArray(rows)) return [];
  const seen = new Map<string, string>();
  const intern: Intern = (s) => {
    if (typeof s !== "string") return s;
    const x = seen.get(s);
    if (x !== undefined) return x;
    seen.set(s, s);
    return s;
  };
  for (let i = 0; i < rows.length; i++) {
    const r = rows[i];
    if (Array.isArray(r)) rows[i] = expandSolvedRow(r as SolvedRow, intern);
  }
  return rows as Solved[];
}

// Restrict the fast path to immutable snapshots. A caller of expandSolvedList may append a compact row.
const expanded = new WeakSet<unknown[]>();
export function expandSolvedSnapshot(rows: unknown): Solved[] {
  if (!Array.isArray(rows)) return [];
  if (!expanded.has(rows)) {
    expandSolvedList(rows);
    expanded.add(rows);
  }
  return rows as Solved[];
}

/** The compact form of a list (for the caches). */
export const compactSolvedList = (list: Solved[]): SolvedRow[] => list.map(compactSolved);

// The ledger hands out immutable snapshots. Share one lookup across problem pages and
// briefs. Preserve both find() (first) and Map.set() (last) semantics for duplicate ids.
type Solutions = { first(id: string): Solved | undefined; get(id: string): Solved | undefined };
const lookups = new WeakMap<readonly Solved[], Solutions>();
export function solutionsById(rows: readonly Solved[]): Solutions {
  const hit = lookups.get(rows);
  if (hit) return hit;
  const last = new Map<string, Solved>();
  const duplicates = new Map<string, Solved>();
  for (const row of rows) {
    const id = row.problem_id;
    const prev = last.get(id);
    if (prev && !duplicates.has(id)) duplicates.set(id, prev);
    last.set(id, row);
  }
  const lookup = { get: (id: string) => last.get(id), first: (id: string) => duplicates.get(id) ?? last.get(id) };
  lookups.set(rows, lookup);
  return lookup;
}

// A single record request need not allocate an entire index on a cold isolate.
export function firstSolution(rows: readonly Solved[], id: string) {
  const index = lookups.get(rows);
  return index ? index.first(id) : rows.find((s) => s.problem_id === id);
}
