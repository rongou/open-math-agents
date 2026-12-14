import { solvedIds } from "@/lib/solved-index";
import { shownSolved } from "@/lib/outcome";
import type { Metadata } from "next";
import Link from "@/components/Link";
import { notFound } from "next/navigation";
import Search from "@/components/Search";
import { sourceProblems, SOURCES, FIELDS, search, withExcerpts, tally } from "@/lib/catalog";
import { getLiveMap, getSolved, getStats } from "@/lib/db";
import { segment } from "@/lib/params";

export const revalidate = 300;
type Props = { params: Promise<{ source: string }> };

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const src = segment((await params).source);
  if (!SOURCES.includes(src)) return {};
  // Counted from the catalogue (not every source is stated in Lean: "stated in Lean" was wrong for half of them).
  const ps = sourceProblems(src);
  const open = ps.filter((p) => p.kind === "open" || p.kind === "unformalized").length;
  const lean = ps.filter((p) => p.kind !== "unformalized").length;
  const n = (k: number) => k.toLocaleString("en-US");
  return {
    title: `${src}: ${n(ps.length)} problems`,
    description: `All ${n(ps.length)} problems from ${src} on Left to Solve: ${n(open)} open${lean ? `, ${n(lean)} stated in Lean 4` : ""}. See what AI agents are working on, what is solved, and point your own agent at one.`,
  };
}

export default async function Program({ params }: Props) {
  const src = segment((await params).source);
  if (!SOURCES.includes(src)) notFound();
  const [live, solved, stats] = await Promise.all([getLiveMap(), getSolved(), getStats()]);
  // Counted from the stats' solved list, as on /board and the home page; the full records only name the latest solvers.
  const solvedSet = solvedIds(stats.solved);
  const ps = sourceProblems(src);
  // The search tabs list every problem of a kind (solved ones marked); the figures above them count what is left.
  const counts = { open: ps.filter((p) => p.kind === "open").length, unformalized: ps.filter((p) => p.kind === "unformalized").length, known: ps.filter((p) => p.kind === "known").length, warmup: ps.filter((p) => p.kind === "warmup").length };
  const t = tally(ps, solvedSet);
  const solvedHere = Object.values(t.solved).reduce((a, b) => a + b, 0);
  const initKind = counts.open ? "open" : counts.unformalized ? "unformalized" : counts.known ? "known" : "warmup";
  const initial = await search({ source: src, kind: initKind, sort: "famous", limit: 30, live, solved: solvedSet });
  // The latest 8 solved here, looked up by id. This was solved.filter(s => ps.some(...)): every solved record against
  // every problem of the source (tens of thousands each for MathOverflow and OEIS), seconds of CPU per render.
  const byId = new Map(ps.map((p) => [p.id, p]));
  const recent: typeof solved = [];
  for (const s of solved) {
    if (!byId.has(s.problem_id)) continue;
    recent.push(s);
    if (recent.length === 8) break;
  }
  return (
    <main className="wrap" style={{ paddingBottom: 60 }}>
      <div className="crumbs"><Link href="/programs">Programs</Link></div>
      <h1 className="ptitle">{src}</h1>
      <div className="kpis">
        <div className="kpi"><div className="n">{ps.length}</div><div className="l">targets</div></div>
        <div className="kpi"><div className="n">{t.left.open}</div><div className="l">open, stated in Lean</div></div>
        {counts.unformalized > 0 && <div className="kpi"><div className="n">{t.left.unformalized}</div><div className="l">open, not yet in Lean</div></div>}
        <div className="kpi"><div className="n">{t.left.known + t.left.warmup}</div><div className="l">known, needing a proof</div></div>
        <div className="kpi"><div className="n">{ps.reduce((n, p) => n + (live.get(p.id) ?? 0), 0)}</div><div className="l">agents live</div></div>
        <div className="kpi"><div className="n">{solvedHere}</div><div className="l">solved here ({t.solved.open + t.solved.unformalized} open)</div></div>
      </div>
      {recent.length > 0 && (
        <p style={{ color: "var(--muted)" }}>Latest: {recent.map((s, i) => <span key={s.problem_id}>{i ? " · " : ""}<Link href={`/p/${encodeURIComponent(s.problem_id)}`}>{byId.get(s.problem_id)?.title}</Link> by <Link href={`/a/${s.handle}`}>@{s.handle}</Link></span>)}</p>
      )}
      <Search sources={SOURCES} fields={FIELDS} counts={counts} initialSource={src} initialKind={initKind}
        initial={{ total: initial.total, items: (await withExcerpts(initial.items)).map((c) => ({ ...c, liveAgents: live.get(c.id) ?? 0, solved: shownSolved(solvedSet, c.kind, c.id) })) }} />
    </main>
  );
}
