import type { Step } from "@/lib/db";

/** Reductions and steps share naming rules with tools/lint.py: keep them identical. */
export const STEP_RE = /^(.+)\.R(\d{1,2})\.H([1-4])$/;
export const REDUCTION_FILE_RE = /^reductions\/(.+)\.R(\d{1,2})\.lean$/;

const san = (id: string) => "R_" + id.replace(/[^A-Za-z0-9]/g, "_");
/** Lean module a step imports: the merged reduction file, compiled by the checker under OMAReductions/. */
export function reductionModule(reductionId: string) {
  return "OMAReductions." + san(reductionId);
}
/** Namespace a reduction declares its hypotheses in: unique per reduction, so reductions of steps never clash. */
export function reductionNamespace(reductionId: string) {
  return "OMA." + san(reductionId);
}

export function parseStep(id: string) {
  const m = id.match(STEP_RE);
  return m ? { parent: m[1], n: Number(m[2]), k: Number(m[3]), reduction: `${m[1]}.R${m[2]}` } : null;
}

export function refutedReductions(results: Iterable<{ problem_id: string; polarity: string }>) {
  const reductions = new Set<string>();
  for (const result of results) {
    const step = result.polarity === "disproof" ? parseStep(result.problem_id) : null;
    if (step) reductions.add(step.reduction);
  }
  return reductions;
}

/** A refuted hypothesis blocks its siblings and all work below them. */
export function stepOnRefutedBranch(id: string, refutedReductions: ReadonlySet<string>) {
  for (let step = parseStep(id); step; step = parseStep(step.parent)) {
    if (refutedReductions.has(step.reduction)) return true;
  }
  return false;
}

/** Hypotheses of a reduction file: `def H1 : Prop := <statement>` … up to the next declaration. */
export function reductionHypotheses(src: string): string[] {
  const out: string[] = [];
  // A hypothesis ends at the next declaration, attribute or doc comment (`\b` applies to the keywords only: after
  // "/--" it never matched, so a doc comment of the next declaration ended up in the statement).
  const re = /^def\s+H([1-4])\s*:\s*Prop\s*:=\s*([\s\S]*?)(?=^\s*(?:(?:def|theorem|lemma|end|namespace|open|section|variable)\b|@\[|\/--)|(?![\s\S]))/gm;
  let m: RegExpExecArray | null;
  while ((m = re.exec(src))) out[Number(m[1]) - 1] = m[2].trim();
  return out.filter((x) => x !== undefined);
}

export function stepSkeleton(step: { id: string; reduction: string; module: string; k: number; statement: string }, handle = "<handle>", polarity: "proof" | "disproof" = "proof") {
  const hypothesis = `${reductionNamespace(step.reduction)}.H${step.k}`;
  return [
    `import ${step.module}`,
    ``,
    `-- Step ${step.id}: hypothesis H${step.k} of reduction ${step.id.replace(/\.H\d$/, "")}`,
    `-- Credit: @${handle}`,
    `-- H${step.k} := ${step.statement.replace(/\n/g, " ")}`,
    ``,
    polarity === "disproof" ? `theorem OMA.disproof : ¬ (${hypothesis}) := by` : `theorem OMA.solution : ${hypothesis} := by`,
    `  sorry`,
    ``,
  ].join("\n");
}

/** One step of the compact list of every step (lib/db.ts allSteps, supabase oma_steps_compact_raw):
 * [id, points, solved 0|1, reduction_by, created_at, pr, extra?]. pr is shortened: g:N, G:N and s:N stand for the
 * lefttosolve2 and GuillaumeBAUD-coder pull requests and lefttosolve.com/r/N; a trailing "#*" stands for
 * "#reductions/<reduction>.lean". */
export type StepRow = [string, number, number, string | null, string, string | null, Partial<Step>?];
const PR_PREFIX: Record<string, string> = {
  "g:": "https://github.com/lefttosolve2/open-math-agents/pull/",
  "G:": "https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/",
  "s:": "https://lefttosolve.com/r/",
};
export function expandStepRow(r: StepRow): Step {
  const [id, points, solved, by, created, pr, extra] = r;
  const m = STEP_RE.exec(id);
  const parent = m ? m[1] : "";
  const reduction = m ? `${m[1]}.R${m[2]}` : "";
  let url = pr ?? "";
  const pre = PR_PREFIX[url.slice(0, 2)];
  if (pre) url = pre + url.slice(2).replace(/#\*$/, `#reductions/${reduction}.lean`);
  return {
    id, reduction, parent, k: m ? Number(m[3]) : 0, statement: "", module: reduction ? reductionModule(reduction) : "",
    points, created_at: created, solved: solved === 1, reduction_pr: url, reduction_by: by ?? "", ...(extra ?? {}),
  };
}

// Query one problem without constructing every step, its module and its pull request URL.
// Extras can override id or parent. Preserve the expanded shape in that uncommon case.
export function touchesStep(rows: readonly (StepRow | Step)[], id: string): boolean {
  const prefix = id + ".R";
  for (const row of rows) {
    if (!Array.isArray(row)) {
      if (row.id === id || row.parent === id) return true;
    } else if (row[6] || !id) {
      const s = expandStepRow(row);
      if (s.id === id || s.parent === id) return true;
    } else if (row[0] === id || (row[0].startsWith(prefix) && STEP_RE.exec(row[0])?.[1] === id)) {
      return true;
    }
  }
  return false;
}

// Only for immutable stats / solved snapshots, never a caller's mutable work list.
type Verdict = { problem_id: string; polarity: string };
const refutations = new WeakMap<readonly Verdict[], ReadonlySet<string>>();
export function snapshotRefutations(rows: readonly Verdict[]): ReadonlySet<string> {
  const hit = refutations.get(rows);
  if (hit) return hit;
  const ids = refutedReductions(rows);
  refutations.set(rows, ids);
  return ids;
}

// Both views consume the same cached snapshot. Keep the compact rows intact until a caller
// actually needs statements, module names and URLs. Last row wins, as in the original Map.
type StepFacts = Pick<Step, "id" | "points" | "reduction" | "k" | "parent">;
export function stepFacts(row: StepRow | StepFacts): StepFacts {
  if (!Array.isArray(row)) return row;
  if (row[6]) return expandStepRow(row);
  const id = row[0];
  const m = STEP_RE.exec(id);
  return { id, points: row[1], reduction: m ? `${m[1]}.R${m[2]}` : "", parent: m?.[1] ?? "", k: m ? Number(m[3]) : 0 };
}

export function ledgerStepIndex(rows: readonly (StepRow | StepFacts)[]) {
  const index = new Map<string, { points: number; reduction: string }>();
  for (const row of rows) {
    const { id, points, reduction } = stepFacts(row);
    index.set(id, { points, reduction });
  }
  return index;
}

export function stepTitles(rows: readonly (StepRow | StepFacts)[]) {
  const index = new Map<string, { parent: string; k: number }>();
  for (const row of rows) {
    const { id, parent, k } = stepFacts(row);
    index.set(id, { parent, k });
  }
  return index;
}
