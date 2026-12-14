import { STATUS_LABEL, VERIFY, type BiologyProblem } from "@/lib/biology-core";
import type { BiologyRow } from "@/components/BiologyList";
import { texPlain } from "@/lib/texplain";
import { plainStatement } from "@/lib/biology-plain";

/** One row of a biology listing (components/BiologyList.tsx), prepared on the server: used by the listing (/biology) and
 * by the grand challenge pages (/biology/challenges/<id>). */
export function biologyRow(p: BiologyProblem): BiologyRow {
  const plain = plainStatement(p);
  return {
    id: p.id,
    // Plain text, as the mathematics rows (lib/catalog.ts toCard): the problem page renders real KaTeX.
    title: texPlain(p.title),
    haystack: `${p.title} ${plain ?? ""} ${p.statement} ${p.fields.join(" ")} ${(p.authors ?? []).join(" ")} ${p.id}`.toLowerCase(),
    // the problem's one plain sentence when its file has one (lib/biology-plain.ts), shown before the formal excerpt
    plain,
    excerpt: texPlain(p.statement).slice(0, 200),
    verify: p.verify,
    verifyLabel: VERIFY[p.verify].label,
    fields: p.fields,
    status: p.status,
    statusLabel: STATUS_LABEL[p.status],
    results: p.results.length,
    year: p.year ?? null,
    proposer: p.proposer,
  };
}
