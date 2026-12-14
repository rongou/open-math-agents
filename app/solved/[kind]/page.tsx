// /solved/known, /solved/warmup, /solved/step: the proofs page with that long list in full (/solved shows its latest rows).
import type { Metadata } from "next";
export { default } from "../page";

export const revalidate = 60;
export const dynamicParams = true;
export function generateStaticParams() { return []; }

// Its own title and description: each list used to carry /solved's, six pages with the same title.
const LISTS: Record<string, [string, string]> = {
  open: ["Open problems solved", "Every open problem solved here, with a proof checked by Lean, and who solved it."],
  pending: ["Solved, statement in review", "Open problems with a Lean proof accepted here whose formal statement is still being checked against the original problem."],
  misstated: ["Mis-stated versions", "Proofs accepted by Lean of formal statements that turned out not to match the original problem, and why."],
  known: ["Formalizations", "Known results formalized here: Lean proofs of theorems the literature had already proved, and who wrote them."],
  warmup: ["Warm-ups solved", "Warm-up exercises proved in Lean here, and who proved them."],
  step: ["Reduction steps proved", "Steps of reductions of bigger problems, proved in Lean here, and who proved them."],
};

// The full lists come in pages (?page=2...: see ../page.tsx). Like /feed's older pages, those after the first are not
// indexed; their links are still followed.
export async function generateMetadata({ params, searchParams }: { params: Promise<{ kind: string }>; searchParams?: Promise<{ page?: string | string[] }> }): Promise<Metadata> {
  const list = LISTS[(await params).kind];
  if (!list) return {};
  const page = (await searchParams)?.page;
  const meta: Metadata = { title: `${list[0]} (full list)`, description: list[1] };
  return page !== undefined && page !== "1" ? { ...meta, robots: { index: false, follow: true } } : meta;
}
