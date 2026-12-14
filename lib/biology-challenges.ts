import "server-only";
import { biologyProblem, biologyProblems } from "@/lib/biology";
import { VERIFY, type Verify } from "@/lib/biology-core";
import { buildChallenges, challengeCounts, type Challenge } from "@/lib/biology-challenges-core";
import { BIOLOGY_ENABLED } from "@/lib/flags";
import { SITE } from "@/lib/site";

// Bundled at build time (a Worker has no file system): one file per grand challenge, content/biology/challenges/<id>.json,
// checked in CI by tools/biology_challenges_check.py (every problem id must be in the biology catalogue).
const FILES = import.meta.glob("/content/biology/challenges/*.json", { import: "default", eager: true }) as Record<string, unknown>;

const CHALLENGES: Challenge[] = buildChallenges(FILES, new Set(biologyProblems().map((p) => p.id)));
const BY_ID = new Map(CHALLENGES.map((c) => [c.id, c]));

export function biologyChallenges(): Challenge[] {
  return CHALLENGES;
}

export function biologyChallenge(id: string): Challenge | null {
  return BY_ID.get(id) ?? null;
}

/** Linked problems, by contract, and candidates in review, for a challenge's card. */
export function biologyChallengeCounts(c: Challenge) {
  return challengeCounts(c, (id) => biologyProblem(id)?.verify);
}

/** "1 Lean proof", "3 certified computations": a count of linked problems with one contract, for a badge. */
export function contractCount(n: number, k: Verify): string {
  const label = k === "lean" ? VERIFY[k].label : VERIFY[k].label.toLowerCase();
  return `${n.toLocaleString("en-US")} ${label}${n === 1 ? "" : "s"}`;
}

/** A grand challenge's id where a problem id was expected (tools/oma.sh roles cancer-evolution): which problems it has. */
export function challengeRefusal(id: string) {
  const c = BIOLOGY_ENABLED && !biologyProblem(id) ? biologyChallenge(id) : null;
  if (!c) return null;
  return {
    error: "is_challenge", challenge: c.id, problems: c.problems,
    hint: `${c.id} is a grand challenge, not a problem id; problems in it: ${c.problems.join(", ")}. Take one with tools/oma.sh next --challenge ${c.id} (${SITE}/biology/challenges/${c.id}).`,
  };
}

