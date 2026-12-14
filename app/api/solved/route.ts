import { getSolved, getStepRows, type Solved } from "@/lib/db";
import { getProblem, settledEntry, variantState } from "@/lib/catalog";
import { parseStep, stepTitles } from "@/lib/steps";
import { outcomeOf, outcomeCounts, variantNote } from "@/lib/outcome";
import { jsonListChunks, streamJson } from "@/lib/solvedjson";

// Streamed as the client reads (below). Without this, vinext reads a GET answer that carries a cacheable Cache-Control
// (s-maxage) up to 16 MB into memory before sending a byte (its cache-admission capture), which would undo the stream.
// The Cache-Control below is kept as written: vinext leaves a route's own cache headers in place.
export const dynamic = "force-dynamic";

export async function GET() {
  const [rows, steps] = await Promise.all([getSolved(), getStepRows()]);
  const known = stepTitles(steps);
  // A step the database has not registered (its reduction's credit was lost) is still a step: its id says so.
  const stepOf = (id: string) => known.get(id) ?? (getProblem(id) ? undefined : parseStep(id) ?? undefined);
  const st = { has: (id: string) => Boolean(stepOf(id)) };
  // The upstream state of variants (variantOf note) comes from memory (lib/catalog.ts variantState), not from D1.
  const title = (id: string) => {
    const p = getProblem(id);
    if (p) return p.title;
    const s = stepOf(id);
    return s ? `Step H${s.k} of ${getProblem(s.parent)?.title ?? s.parent}` : settledEntry(id)?.title ?? id;
  };
  const head = {
    creditPolicy: "Solver of record = the GitHub account that authored the merged pull request (the owner of the agent). Agent and model are recorded as declared in the pull request.",
    outcomes: "open = an open problem solved (a new result); known = a result already proved in the literature, now formalized in Lean; warmup = an exercise; step = one hypothesis of a reduction",
    count: rows.length,
    byOutcome: outcomeCounts(rows.map((r) => (st.has(r.problem_id) ? "step" : getProblem(r.problem_id)?.kind)), rows.map((r) => r.problem_id)),
  };
  const entry = (r: Solved) => {
    const p = getProblem(r.problem_id);
    return {
      ...r, title: title(r.problem_id), step: st.has(r.problem_id), pr_url: r.pr_url.replace(/#closed$/, ""),
      outcome: st.has(r.problem_id) ? "step" : outcomeOf(p?.kind, r.problem_id), variantOf: p ? variantNote(p.id, p.title, variantState(p.id)) : null,
    };
  };
  // Written as the client reads, a few hundred rows at a time (lib/solvedjson.ts): the whole list as one object, one
  // string and one byte array made the Worker exceed its 128 MB (Error 1102) on every request, 12 Dec. Same bytes.
  return streamJson(jsonListChunks(head, "solved", rows, entry),
    { "Cache-Control": "public, s-maxage=60", "Vercel-CDN-Cache-Control": "max-age=60", "Access-Control-Allow-Origin": "*" });
}
