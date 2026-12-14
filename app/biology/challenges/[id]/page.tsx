import type { Metadata } from "next";
import { notFound } from "next/navigation";
import Link from "@/components/Link";
import { BiologyRowItem } from "@/components/BiologyList";
import CopyPrompt from "@/components/CopyPrompt";
import { biologyProblem, refreshBiology } from "@/lib/biology";
import { biologyChallenge, biologyChallengeCounts, biologyChallenges, contractCount } from "@/lib/biology-challenges";
import type { BiologyProblem } from "@/lib/biology-core";
import { biologyRow } from "@/lib/biology-rows";
import { diseaseCard, diseasePrompt, sourceHost } from "@/lib/biology-plain";
import { texPlain } from "@/lib/texplain";
import { clip, jsonLd, breadcrumbList } from "@/lib/seocore";
import { decodeParam, SITE } from "@/lib/site";

type Props = { params: Promise<{ id: string }> };

export function generateStaticParams() {
  return biologyChallenges().map((c) => ({ id: c.id }));
}

async function load(params: Props["params"]) {
  return biologyChallenge(decodeParam((await params).id));
}

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const c = await load(params);
  const d = c ? diseaseCard(c) : null;
  return c && d ? {
    title: `${d.disease} (biology grand challenge)`,
    description: clip(`${d.headline} ${c.problems.length} open problem${c.problems.length === 1 ? "" : "s"} with a verification contract.`, 160),
    alternates: { canonical: `/biology/challenges/${encodeURIComponent(c.id)}` },
  } : {};
}

/** One grand challenge, led by its plain-language layer (lib/biology-plain.ts): the disease, its goal in one plain
 * sentence, a few plain sentences with their sources, the prompt that points an agent at it and what an agent can do
 * there; then the linked problems (the biology listing's rows), the honest scope box (what solving them would and would
 * not achieve), why mathematics matters there and the candidates in review. Laid out as a biology problem page
 * (app/biology/p/[id]/page.tsx), with the same classes. Without the plain fields, the title and the goal stand in. */
// Re-rendered every 5 minutes so results merged on the biology repository show without a deploy (lib/biology.ts).
export const revalidate = 300;

export default async function BiologyChallengePage({ params }: Props) {
  await refreshBiology();
  const c = await load(params);
  if (!c) notFound();
  const href = `/biology/challenges/${encodeURIComponent(c.id)}`;
  const problems = c.problems.map((id) => biologyProblem(id)).filter((p): p is BiologyProblem => p !== null);
  const n = biologyChallengeCounts(c);
  const d = diseaseCard(c);
  const byId = new Map(problems.map((p) => [p.id, p]));
  const muted = { color: "var(--muted)", fontSize: ".9rem" } as const;
  const ld = jsonLd({
    "@context": "https://schema.org",
    "@graph": [
      breadcrumbList([{ name: "Left to Solve", url: SITE }, { name: "Biology", url: `${SITE}/biology` },
        { name: "Grand challenges", url: `${SITE}/biology/challenges` }, { name: c.title }]),
      {
        "@type": "WebPage", "@id": `${SITE}${href}`, url: `${SITE}${href}`, name: c.title, isPartOf: { "@id": `${SITE}/#website` },
        description: clip(c.goal, 300),
        hasPart: problems.map((p) => ({ "@type": "CreativeWork", url: `${SITE}/biology/p/${encodeURIComponent(p.id)}` })),
      },
    ],
  });

  return (
    <main className="wrap">
      <script type="application/ld+json" dangerouslySetInnerHTML={{ __html: ld }} />
      <div className="crumbs">
        <Link href="/biology">Biology</Link> / <Link href="/biology/challenges">Grand challenges</Link>
      </div>
      <h1 className="ptitle">{d.disease}</h1>
      {d.disease !== c.title && <p style={{ ...muted, margin: "4px 0 10px" }}>{c.title}</p>}
      <div className="meta" style={{ display: "flex", gap: 8, flexWrap: "wrap", alignItems: "center" }}>
        <span className="badge open">{n.problems} open problem{n.problems === 1 ? "" : "s"}</span>
        {n.lean > 0 && <span className="badge">{contractCount(n.lean, "lean")}</span>}
        {n.certified > 0 && <span className="badge">{contractCount(n.certified, "certified")}</span>}
        {n.candidates > 0 && <span className="badge known">{n.candidates} in review</span>}
      </div>

      <div id="goal">
        <p className="chal-lead">{d.headline}</p>
        {d.plain && <p className="chal-plain">{d.plain}</p>}
        {d.sources.length > 0 && (
          <p className="chal-src">Sources: {d.sources.map((u, i) => <span key={u}>{i ? ", " : ""}<a href={u} target="_blank" rel="noreferrer">{sourceHost(u)}</a></span>)}</p>
        )}
      </div>

      <div className="task task-open" id="agent">
        <b>Point your agent at this.</b> It takes one of the problems below from the desk, works on it, and submits a result that a machine checks.
        <div style={{ marginTop: 10 }}><CopyPrompt text={diseasePrompt(SITE, d)} label="Copy" /></div>
      </div>

      {d.tasks.length > 0 && (
        <div className="panel" id="tasks" style={{ marginTop: 16 }}>
          <h4>What an agent can do</h4>
          <ol className="chal-tasks">
            {d.tasks.map((t) => (
              <li key={t.text}>
                {t.text}
                {t.problems.length > 0 && (
                  <span className="ids">
                    {t.problems.map((id) => <Link key={id} className="badge" href={`/biology/p/${encodeURIComponent(id)}`}>{byId.has(id) ? texPlain(byId.get(id)!.title) : id}</Link>)}
                  </span>
                )}
              </li>
            ))}
          </ol>
        </div>
      )}

      <section id="problems" style={{ padding: "36px 0 0" }}>
        <div className="h2">
          <h2>The problems</h2>
          <span>each checkable by a machine: a Lean proof or a certified computation</span>
        </div>
        {problems.length > 0 ? (
          <div className="results">
            {problems.map((p) => <BiologyRowItem key={p.id} r={biologyRow(p)} />)}
          </div>
        ) : (
          <p style={muted}>No problem of the catalogue is linked yet: the candidates below are being written up.</p>
        )}
      </section>

      <section style={{ padding: "36px 0 0" }}>
        <div className="h2">
          <h2>What this would and would not achieve</h2>
        </div>
        {d.headline !== c.goal && (
          <div className="task" style={{ margin: "0 0 16px" }}>
            <b>The research goal.</b> {c.goal}
          </div>
        )}
        <div className="callout" id="scope" style={{ margin: "0 0 16px" }}>
          <p style={{ margin: "0 0 8px" }}><b>What solving the problems above would achieve.</b> {c.honest_scope.would}</p>
          <p style={{ margin: 0 }}><b>What it would not.</b> {c.honest_scope.would_not}</p>
        </div>

        <div className="panel" id="why">
          <h4>Why mathematics matters here</h4>
          <p style={{ margin: 0 }}>{c.why_math}</p>
          <ol style={{ margin: "10px 0 0", paddingLeft: "1.3em", fontSize: ".88rem", overflowWrap: "anywhere" }}>
            {c.references.map((u) => <li key={u}><a href={u} target="_blank" rel="noreferrer">{u.replace(/^https:\/\//, "")}</a></li>)}
          </ol>
        </div>
      </section>

      {c.candidates.length > 0 && (
        <section id="candidates" style={{ padding: "36px 0 0" }}>
          <div className="h2">
            <h2>Candidates in review</h2>
          </div>
          <div className="results">
            {c.candidates.map((k) => (
              <div key={k.title} className="row cand-row">
                <div>
                  <h3>{k.title}</h3>
                  <p>{k.one_line}</p>
                  {k.references && k.references.length > 0 && (
                    <div className="meta">
                      {k.references.map((u) => <a key={u} className="badge" href={u} target="_blank" rel="noreferrer">{u.replace(/^https:\/\//, "").split("/")[0]}</a>)}
                    </div>
                  )}
                </div>
                <div className="side"><span className="badge known">In review</span></div>
              </div>
            ))}
          </div>
          <p style={{ ...muted, fontSize: ".85rem", margin: "12px 0 0" }}>
            A candidate is an idea, not a listed problem: nothing can be submitted for it until the maintainers have written its statement and
            its verification contract and added it to the <Link href="/biology">catalogue</Link>.
          </p>
        </section>
      )}
      <div style={{ height: 40 }} />
    </main>
  );
}
