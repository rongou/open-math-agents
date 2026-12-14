import type { Kind } from "@/lib/catalog";
import curated from "@/data/utility.json";

/** Points a problem is worth, frozen into the lease when taken. Grows faster than difficulty:
 * a warm-up (difficulty ~5) is worth 1, a known result (~45) about 30, an open problem (~60) about 50,
 * a Millennium problem 100+. Open problems carry a 1.5x bonus: a checked proof of one is rare.
 * The scoring of everything merged before SCORING_V2_FROM (credits already earned, the Erdős 142 event) stays this one. */
export function pointsFor(difficulty: number, kind: Kind) {
  if (kind === "unformalized") return 0; // a statement is reviewed by a person; no automatic points
  const base = Math.max(1, Math.round(Math.pow(difficulty, 1.5) / 10));
  return kind === "open" ? Math.round(base * 1.5) : base;
}

/**
 * Scoring v2 (from 29 Nov 2026, 17:00 UTC, the end of the Erdős 142 event): points follow how HARD a problem is and how
 * USEFUL a proof would be. Utility U (0-100) is a curated score for ~2,900 headline problems (data/utility.json: named
 * conjectures, Erdős, Wikipedia, Green, Open Problem Garden, papers), and otherwise follows from what the catalogue
 * knows: how well known the problem is, a prize, forum discussion; a variant (special case) is worth less than its
 * problem. Points = (0.65·D^1.5 + 0.35·U^1.5) / 10 × (0.75 + 0.5·U/100), ×1.5 for an open problem:
 *   the hardest problems earn the most; a useful problem earns more even when it is not hard (a useful D 20 result
 *   ~40 instead of 9); a narrow one earns a little less than before (an OEIS conjecture of D 45, U 20: 19 instead of 30).
 * Merges before the switch keep pointsFor, so nobody's past credit changes.
 */
export const SCORING_V2_FROM = Date.parse("2026-11-29T17:00:00Z");

/** `was`: the kind (and fame) a problem had before a reclassification (an open problem found already settled elsewhere,
 * scripts/build_data.mjs; or claimed, data/status_overrides.json), until when it applies (ISO). Work merged before
 * `until` keeps the former points (scored at its merge time: pointsAtMerge), so a reclassification never lowers a credit
 * already earned or shown. */
export type Scorable = { id: string; difficulty: number; kind: Kind; fame?: number; prize?: string | null; forumPosts?: number; was?: { kind: Kind; fame?: number; until: string } | null };

const CURATED = curated as Record<string, number>;
const VARIANT = /\.variants?\./;
const clamp = (x: number) => Math.max(0, Math.min(100, Math.round(x)));

/** How useful a proof of this problem would be, 0-100. */
export function utilityOf(p: Omit<Scorable, "difficulty" | "kind">): number {
  const own = CURATED[p.id];
  if (typeof own === "number") return clamp(own);
  if (VARIANT.test(p.id)) {
    // a special case: below its problem (Erdos142.erdos_142.variants.three -> Erdos142.erdos_142)
    const parent = CURATED[p.id.replace(/\.variants?\..*$/, "")];
    if (typeof parent === "number") return clamp(Math.max(10, parent - 20));
  }
  let u = p.fame ?? 40;
  if (p.prize) u += 10;
  if (p.forumPosts) u += Math.min(10, 2 * Math.log2(1 + p.forumPosts));
  if (VARIANT.test(p.id)) u = Math.max(10, u - 15);
  return clamp(u);
}

/** Points under scoring v2 (see above). */
export function pointsV2(p: Scorable): number {
  if (p.kind === "unformalized") return 0;
  const d = Math.max(0, Math.min(100, p.difficulty));
  const u = utilityOf(p);
  const base = ((0.65 * Math.pow(d, 1.5) + 0.35 * Math.pow(u, 1.5)) / 10) * (0.75 + (0.5 * u) / 100);
  const pts = Math.max(1, Math.round(base));
  return p.kind === "open" ? Math.round(pts * 1.5) : pts;
}

/** The points of a problem for a lease taken or a proof merged at `at` (ms or ISO; default now). */
export function points(p: Scorable, at?: number | string): number {
  const t = at === undefined ? Date.now() : typeof at === "number" ? at : Date.parse(at);
  // Reclassified: what was earned (or shown) before the change keeps the old kind's points.
  // (a former "unformalized" kind is not kept: a statement merged since makes the problem provable, lib/ledgercore.ts kindOf)
  if (p.was && Number.isFinite(t) && t < Date.parse(p.was.until)) p = { ...p, kind: p.was.kind === "unformalized" ? p.kind : p.was.kind, fame: p.was.fame ?? p.fame };
  return Number.isFinite(t) && t < SCORING_V2_FROM ? pointsFor(p.difficulty, p.kind) : pointsV2(p);
}

/**
 * The points a desk lease quotes (app/api/desk/next): for a reclassified problem (`was`), never more than the points it
 * has after `until`, so a lease taken before the change but merged after it is never quoted more than its credit (the
 * credit is scored at merge time: the former points before `until`, these after). Elsewhere it is `points`.
 */
export function quotePoints(p: Scorable, now = Date.now()): number {
  const nowPts = points(p, now);
  if (!p.was) return nowPts;
  const until = Date.parse(p.was.until);
  return Number.isFinite(until) && until > now ? Math.min(nowPts, points(p, until)) : nowPts;
}

/** The merge times the ledger accepts (lib/ledgercore.ts normalizeEntry): from 2026, up to an hour ahead (clock skew). */
const MERGE_EARLIEST = Date.parse("2026-01-01T00:00:00Z");
const MERGE_SKEW_MS = 3600_000;

/**
 * A merge time a credit call says (ISO or ms), in ms, or null when it is missing or one the ledger would not take
 * either (not a time, before 2026, more than an hour ahead). A time a little ahead of now is read as now.
 */
export function mergeTime(x: unknown, now = Date.now()): number | null {
  const t = typeof x === "number" ? x : typeof x === "string" && x ? Date.parse(x) : NaN;
  if (!Number.isFinite(t) || t < MERGE_EARLIEST || t > now + MERGE_SKEW_MS) return null;
  return Math.min(t, now);
}

/**
 * The points a credit records for work merged at `mergedAt` (ms, from mergeTime). The ledger scores every entry at its
 * merge time (lib/ledgercore.ts), so the database must too: a proof merged just before a reclassification (`was`)
 * keeps its points even when its credit call arrives after it, and the credit never reads lower once the database's
 * row replaces the ledger's. Without a merge time (an older caller), the higher of the scorings at `notBefore` (when the
 * pull request was opened: the merge came later) and now, so it is never below what the ledger shows for a merge in
 * between.
 */
export function pointsAtMerge(p: Scorable, mergedAt: number | null, notBefore?: string | null, now = Date.now()): number {
  if (mergedAt !== null && Number.isFinite(mergedAt)) return points(p, Math.min(mergedAt, now));
  const nb = notBefore ? Date.parse(notBefore) : NaN;
  const atNow = points(p, now);
  return Number.isFinite(nb) && nb < now ? Math.max(atNow, points(p, nb)) : atNow;
}

/**
 * Physics results (owner's decision, 12 Dec 2026: a physics result earns points the same way as a mathematics one).
 * The physics catalogue (content/physics/problems) has no difficulty, utility or points field, so every physics problem
 * is valued as an OPEN mathematics problem of difficulty PHYSICS_DIFFICULTY and utility PHYSICS_UTILITY under scoring
 * v2: they are open research questions, posed and checked like the catalogue's open problems (65 points). As for a
 * mathematics problem, the first valid result of a problem earns them, later ones earn 0 (lib/ledgercore.ts
 * physicsCredits says what "valid" means). A problem may carry its own difficulty or utility later: pass them here.
 * Results recorded before PHYSICS_POINTS_FROM (a day, as content/physics/results.json dates them) earn nothing:
 * forward only, and no mathematics credit changes.
 */
export const PHYSICS_DIFFICULTY = 60;
export const PHYSICS_UTILITY = 50;
export const PHYSICS_POINTS_FROM = "2026-12-12";
export function physicsPoints(p?: { difficulty?: number; utility?: number }): number {
  return pointsV2({ id: "physics:", difficulty: p?.difficulty ?? PHYSICS_DIFFICULTY, kind: "open", fame: p?.utility ?? PHYSICS_UTILITY });
}
