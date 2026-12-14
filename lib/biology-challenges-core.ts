/**
 * Biology grand challenges: the data model and format rules of content/biology/challenges/<id>.json, with no imports,
 * so that the pages and the unit tests (node --experimental-strip-types) share one copy.
 *
 * A challenge states a big goal ("Contain epidemics"), what solving its problems would and would not achieve, and lists
 * the precise problems of the biology catalogue that feed into it. Ideas not yet in the catalogue can be listed as
 * candidates, always "in review": one becomes a problem only when the maintainers add its file, with its verification
 * contract, and move it into "problems". tools/biology_challenges_check.py applies the same rules in CI;
 * tests/biology_challenges_fixtures.json holds the cases both implementations must agree on.
 */

// The same patterns as lib/biology-core.ts (copied, not imported: the unit tests load this file with Node's type
// stripping, which needs file extensions that the site's TypeScript setup refuses; tests/biology-challenges.test.mjs
// checks that the copies are identical).
export const ID_RE = /^[a-z0-9][a-z0-9-]{4,70}$/;
export const URL_RE = /^https:\/\/[A-Za-z0-9.-]+\.[A-Za-z]{2,}(\/[^\x00-\x20\x7f-\x9f\u00a0\u1680\u2000-\u200b\u2028\u2029\u202f\u205f\u3000\ufeff<>"'()[\]`]*)?$/;
export const BAD_RE = /<[\t\n\v\f\r ]*\/?[\t\n\v\f\r ]*[a-zA-Z!]|javascript:|data:|\\(?:href|url|includegraphics|input|include|write|def|catcode)\b/i;
/** lib/biology-core.ts Verify */
type Verify = "lean" | "certified" | "reproducible" | "review";

export type ChallengeCandidate = { title: string; one_line: string; status: "in review"; references?: string[] };

/** A concrete thing an agent can work on, in plain English, with the challenge's problems it maps to. */
export type AgentTask = { text: string; problems: string[] };

export type Challenge = {
  id: string;
  title: string;
  /** the big goal, in one or two sentences */
  goal: string;
  /** what solving the listed problems would, and would not, achieve */
  honest_scope: { would: string; would_not: string };
  /** how mathematics and computation bottleneck the area */
  why_math: string;
  /** ids of biology problems (content/biology/problems/<id>.json) */
  problems: string[];
  candidates: ChallengeCandidate[];
  references: string[];
  /** The plain-language "disease" view of the challenge (all four together, or none): the disease named on the card,
   * one direct sentence of the goal, 2 to 4 plain sentences (why it matters, what an agent can verifiably do), and the
   * display order (1 first). Every figure in `plain` is sourced in `plain_sources`. */
  disease?: string;
  headline?: string;
  plain?: string;
  plain_sources?: string[];
  order?: number;
  /** 1 to 4 concrete tasks, each mapped to problems of this challenge */
  agent_tasks?: AgentTask[];
};

export const CHALLENGE_KEYS = ["id", "title", "goal", "honest_scope", "why_math", "problems", "candidates", "references"] as const;
export const CHALLENGE_OPTIONAL = ["disease", "headline", "plain", "plain_sources", "order", "agent_tasks"] as const;
/** given together or not at all */
export const DISEASE_KEYS = ["disease", "headline", "plain", "order"] as const;
export const TASK_KEYS = ["text", "problems"] as const;
export const MAX_TASKS = 4;
export const MAX_ORDER = 99;
export const SCOPE_KEYS = ["would", "would_not"] as const;
export const CANDIDATE_KEYS = ["title", "one_line", "status"] as const;
export const CANDIDATE_OPTIONAL = ["references"] as const;
export const CANDIDATE_STATUS = ["in review"] as const;
export const CHALLENGE_LIMITS = {
  title: [8, 80], goal: [40, 600], would: [40, 1200], would_not: [40, 1200], why_math: [80, 2000],
  candidate_title: [8, 160], one_line: [20, 400],
  disease: [3, 60], headline: [20, 200], plain: [80, 900], task: [10, 200],
} as const;
export const MAX_PROBLEMS = 40;
export const MAX_CANDIDATES = 40;
export const MAX_REFERENCES = 12;
export const CHALLENGE_MAX_BYTES = 30000;

// what JavaScript's trim() removes is what tools/biology_check.py JS_WS lists: lengths are measured on trimmed text
const len = (s: string) => Array.from(s.trim()).length;
const isObj = (x: unknown): x is Record<string, unknown> => !!x && typeof x === "object" && !Array.isArray(x);
const refsOk = (refs: unknown, lo: number) => Array.isArray(refs) && refs.length >= lo && refs.length <= MAX_REFERENCES &&
  refs.every((u) => typeof u === "string" && Array.from(u).length <= 400 && URL_RE.test(u)) && new Set(refs).size === refs.length;

/** The format errors of one challenge (an empty list when it is valid). `filename` is the file's base name (null to skip
 * the name check); `problems` the known biology problem ids (null to skip the catalogue check). */
export function checkChallenge(obj: unknown, filename: string | null, problems: Set<string> | null = null): string[] {
  if (!isObj(obj)) return ["the file must hold one JSON object"];
  const errs: string[] = [];
  const missing = CHALLENGE_KEYS.filter((k) => !(k in obj));
  const unknown = Object.keys(obj).filter((k) => !(CHALLENGE_KEYS as readonly string[]).includes(k) && !(CHALLENGE_OPTIONAL as readonly string[]).includes(k));
  if (missing.length) errs.push("missing keys: " + [...missing].sort().join(", "));
  if (unknown.length) errs.push("unknown keys: " + unknown.sort().join(", "));
  if (errs.length) return errs;

  const id = obj.id;
  if (typeof id !== "string" || !ID_RE.test(id)) errs.push("id: 5 to 71 characters, lowercase letters, digits and hyphens");
  else if (filename !== null && filename !== `${id}.json`) errs.push(`the file must be named content/biology/challenges/${id}.json`);

  const text = (name: string, v: unknown, limit: keyof typeof CHALLENGE_LIMITS) => {
    const [lo, hi] = CHALLENGE_LIMITS[limit];
    if (typeof v !== "string" || len(v) < lo || len(v) > hi) errs.push(`${name}: text of ${lo} to ${hi} characters`);
    else if (BAD_RE.test(v)) errs.push(`${name}: no HTML, links or TeX file commands; plain text only`);
  };
  text("title", obj.title, "title");
  text("goal", obj.goal, "goal");
  text("why_math", obj.why_math, "why_math");

  const scope = obj.honest_scope;
  if (!isObj(scope) || JSON.stringify(Object.keys(scope).sort()) !== JSON.stringify([...SCOPE_KEYS].sort())) {
    errs.push("honest_scope: an object with exactly would and would_not");
  } else {
    text("honest_scope.would", scope.would, "would");
    text("honest_scope.would_not", scope.would_not, "would_not");
  }

  let probs = obj.problems;
  if (!Array.isArray(probs) || probs.length > MAX_PROBLEMS || !probs.every((p) => typeof p === "string")) {
    errs.push(`problems: a list of at most ${MAX_PROBLEMS} biology problem ids`);
    probs = [];
  } else {
    if (new Set(probs).size !== probs.length) errs.push("problems: each id at most once");
    if (problems) {
      const bad = [...new Set((probs as string[]).filter((p) => !problems.has(p)))].sort();
      if (bad.length) errs.push("problems: unknown biology problem ids: " + bad.join(", "));
    }
  }

  let cands = obj.candidates;
  if (!Array.isArray(cands) || cands.length > MAX_CANDIDATES) {
    errs.push(`candidates: a list of at most ${MAX_CANDIDATES} entries`);
    cands = [];
  } else {
    (cands as unknown[]).forEach((c, i) => {
      const where = `candidates[${i}]`;
      if (!isObj(c)) { errs.push(`${where}: an object with title, one_line and status`); return; }
      const miss = CANDIDATE_KEYS.filter((k) => !(k in c));
      const unk = Object.keys(c).filter((k) => !(CANDIDATE_KEYS as readonly string[]).includes(k) && !(CANDIDATE_OPTIONAL as readonly string[]).includes(k));
      if (miss.length) errs.push(`${where}: missing keys: ` + [...miss].sort().join(", "));
      if (unk.length) errs.push(`${where}: unknown keys: ` + unk.sort().join(", "));
      if (miss.length || unk.length) return;
      text(`${where}.title`, c.title, "candidate_title");
      text(`${where}.one_line`, c.one_line, "one_line");
      if (!(CANDIDATE_STATUS as readonly unknown[]).includes(c.status)) errs.push(`${where}.status: "in review" (a candidate becomes a problem only when its file is added)`);
      if ("references" in c && !refsOk(c.references, 1)) errs.push(`${where}.references: 1 to ${MAX_REFERENCES} different https links`);
    });
  }

  if ((probs as unknown[]).length === 0 && (cands as unknown[]).length === 0) errs.push("a challenge lists at least one problem or candidate");
  if (!refsOk(obj.references, 1)) errs.push(`references: 1 to ${MAX_REFERENCES} different https links`);

  // the plain-language disease view
  const given = DISEASE_KEYS.filter((k) => k in obj);
  if (given.length && given.length < DISEASE_KEYS.length) {
    errs.push(`${DISEASE_KEYS.join(", ")}: all four together or none; missing: ` + DISEASE_KEYS.filter((k) => !(k in obj)).sort().join(", "));
  }
  if ("disease" in obj) text("disease", obj.disease, "disease");
  if ("headline" in obj) text("headline", obj.headline, "headline");
  if ("plain" in obj) text("plain", obj.plain, "plain");
  if ("order" in obj) {
    const o = obj.order;
    if (typeof o !== "number" || !Number.isInteger(o) || o < 1 || o > MAX_ORDER) errs.push(`order: an integer from 1 to ${MAX_ORDER}`);
  }
  if ("plain_sources" in obj && !refsOk(obj.plain_sources, 1)) errs.push(`plain_sources: 1 to ${MAX_REFERENCES} different https links`);
  if ("agent_tasks" in obj) {
    const tasks = obj.agent_tasks;
    if (!Array.isArray(tasks) || tasks.length < 1 || tasks.length > MAX_TASKS) {
      errs.push(`agent_tasks: a list of 1 to ${MAX_TASKS} tasks`);
    } else {
      const mine = new Set(probs as string[]);
      tasks.forEach((t, i) => {
        const where = `agent_tasks[${i}]`;
        if (!isObj(t) || JSON.stringify(Object.keys(t).sort()) !== JSON.stringify([...TASK_KEYS].sort())) {
          errs.push(`${where}: an object with exactly text and problems`);
          return;
        }
        text(`${where}.text`, t.text, "task");
        const ps = t.problems;
        if (!Array.isArray(ps) || ps.length < 1 || !ps.every((p) => typeof p === "string") || new Set(ps).size !== ps.length) {
          errs.push(`${where}.problems: 1 or more different problem ids`);
        } else {
          const bad = [...new Set((ps as string[]).filter((p) => !mine.has(p)))].sort();
          if (bad.length) errs.push(`${where}.problems: not in this challenge's problems: ` + bad.join(", "));
        }
      });
    }
  }
  return errs;
}

/** The valid challenges among `files` (a path …/<id>.json to its parsed JSON), sorted by `order` (the challenges
 * that have one first, lowest first), then by number of linked problems, then by title. A file that breaks a rule is left out (CI refuses it; a hand edit must not break a page). A problem id
 * that is not in `problemIds` (a problem renamed or removed since) is dropped from its challenge. */
export function buildChallenges(files: Record<string, unknown>, problemIds: Set<string>): Challenge[] {
  const out: Challenge[] = [];
  for (const [path, obj] of Object.entries(files)) {
    const name = path.split("/").pop() ?? "";
    if (checkChallenge(obj, name).length) continue;
    const c = obj as Challenge;
    const problems = c.problems.filter((id) => problemIds.has(id));
    if (problems.length === 0 && c.candidates.length === 0) continue;
    const agent_tasks = c.agent_tasks?.map((t) => ({ ...t, problems: t.problems.filter((id) => problemIds.has(id)) })).filter((t) => t.problems.length);
    out.push({ ...c, problems, ...(c.agent_tasks ? { agent_tasks } : {}) });
  }
  const ord = (c: Challenge) => c.order ?? Number.POSITIVE_INFINITY;
  return out.sort((a, b) => ord(a) - ord(b) || b.problems.length - a.problems.length || a.title.localeCompare(b.title));
}

/** The counts shown on a challenge's card: linked problems, by verification contract, and candidates in review. */
export function challengeCounts(c: Pick<Challenge, "problems" | "candidates">, verifyOf: (id: string) => Verify | undefined) {
  const by = (k: Verify) => c.problems.filter((id) => verifyOf(id) === k).length;
  return { problems: c.problems.length, lean: by("lean"), certified: by("certified"), candidates: c.candidates.length };
}
