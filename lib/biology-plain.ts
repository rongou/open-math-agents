/**
 * The plain-language layer of the biology section: the disease cards at the top of /biology and the lead of each grand
 * challenge page. A challenge file (content/biology/challenges/<id>.json) may carry, besides its formal fields:
 *   disease (the card's title, "Cancer"), headline (one plain sentence: the goal), plain (2 to 4 sentences),
 *   plain_sources (https links), order (cards sorted ascending), agent_tasks ([{ text, problems: [ids] }]);
 * and a problem file an optional plain_statement (one plain sentence, shown above the formal statement).
 * Every field is optional here: a missing or malformed one falls back to the challenge's title and goal (or to nothing),
 * so a page never breaks on a hand edit. The format rules themselves are the checkers' (lib/biology-challenges-core.ts,
 * lib/biology-core.ts, tools/biology_*check.py); this file only reads. No imports (types aside), so that the unit tests
 * (node --experimental-strip-types) load it as is.
 */
import type { Challenge } from "@/lib/biology-challenges-core";

export type AgentTask = { text: string; problems: string[] };

export type DiseaseCard = {
  /** the challenge's id: its page is /biology/challenges/<id>, and tools/oma.sh next --challenge <id> takes one of its problems */
  id: string;
  disease: string;
  headline: string;
  /** 2 to 4 plain sentences, or null when the file has none */
  plain: string | null;
  sources: string[];
  order: number;
  tasks: AgentTask[];
  /** the ids of the challenge's linked problems (the catalogue's, as buildChallenges kept them) */
  problems: string[];
};

const str = (v: unknown): string | null => (typeof v === "string" && v.trim() ? v.trim() : null);
const HTTPS = /^https:\/\/[^\s<>"']+$/;

/** One challenge as a disease card, with fallbacks: disease to the title, headline to the goal. Task problem ids not
 * linked to the challenge (a typo, a problem renamed since) are dropped; a task left with no text is dropped. */
export function diseaseCard(c: Challenge): DiseaseCard {
  const o = c as Challenge & Record<string, unknown>;
  const linked = new Set(c.problems);
  const tasks: AgentTask[] = Array.isArray(o.agent_tasks)
    ? (o.agent_tasks as unknown[]).flatMap((t) => {
        if (!t || typeof t !== "object") return [];
        const text = str((t as { text?: unknown }).text);
        if (!text) return [];
        const ids = (t as { problems?: unknown }).problems;
        const problems = Array.isArray(ids) ? [...new Set(ids.filter((id): id is string => typeof id === "string" && linked.has(id)))] : [];
        return [{ text, problems }];
      })
    : [];
  const sources = Array.isArray(o.plain_sources)
    ? [...new Set((o.plain_sources as unknown[]).filter((u): u is string => typeof u === "string" && HTTPS.test(u)))]
    : [];
  return {
    id: c.id,
    disease: str(o.disease) ?? c.title,
    headline: str(o.headline) ?? c.goal,
    plain: str(o.plain),
    sources,
    order: typeof o.order === "number" && Number.isFinite(o.order) ? o.order : Number.POSITIVE_INFINITY,
    tasks,
    problems: c.problems,
  };
}

/** The disease cards, sorted by `order` (ascending); challenges without one keep their existing order, after the others. */
export function diseaseCards(challenges: Challenge[]): DiseaseCard[] {
  return challenges.map(diseaseCard).map((d, i) => ({ d, i })).sort((a, b) => (a.d.order - b.d.order) || (a.i - b.i)).map(({ d }) => d);
}

/** The one-line prompt of a disease card: the site's join.txt, pointed at that challenge's problems. */
export function diseasePrompt(site: string, d: Pick<DiseaseCard, "id" | "disease">): string {
  return `Read ${site}/join.txt and follow it, working on biology problems for ${d.disease} (tools/oma.sh next --kind biology --challenge ${d.id}).`;
}

/** A problem's plain_statement (one plain sentence), or null when its file has none. */
export function plainStatement(p: object): string | null {
  return str((p as { plain_statement?: unknown }).plain_statement);
}

/** The host of a source link, for its label ("pmc.ncbi.nlm.nih.gov"). */
export const sourceHost = (u: string) => u.replace(/^https:\/\//, "").split(/[/?#]/)[0];
