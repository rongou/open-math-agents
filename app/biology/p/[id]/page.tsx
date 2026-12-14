import type { Metadata } from "next";
import { notFound } from "next/navigation";
import Link from "@/components/Link";
import { biologyProblem, biologyProblems, biologyStatement, refreshBiology } from "@/lib/biology";
import { STATUS_LABEL, VERIFY, deliverables, biologySkeletons, settlingResult, type BiologyProblem, type Verify } from "@/lib/biology-core";
import CopyPrompt from "@/components/CopyPrompt";
import ShareX from "@/components/ShareX";
import BiologyTeam from "@/components/BiologyTeam";
import { ROLES } from "@/lib/biology-roles";
import { biologyIssueUrl, biologyPullUrl, biologyReportUrl, biologyReportsUrl, biologySourceUrl } from "@/lib/biology-links";
import { renderStatement, renderTitle } from "@/lib/render";
import UseCases, { hasUseCases } from "@/components/UseCases";
import { texPlain } from "@/lib/texplain";
import { plainStatement } from "@/lib/biology-plain";
import { jsonLd, breadcrumbList, biologyDescription } from "@/lib/seocore";
import { decodeParam, REPO_URL, SITE } from "@/lib/site";

// Re-rendered every 5 minutes so results merged on the biology repository show without a deploy (lib/biology.ts).
export const revalidate = 300;

type Props = { params: Promise<{ id: string }> };

export function generateStaticParams() {
  return biologyProblems().map((p) => ({ id: p.id }));
}

async function load(params: Props["params"]): Promise<BiologyProblem | null> {
  await refreshBiology();   // results from the biology repository at run time (lib/biology.ts), no deploy needed
  return biologyProblem(decodeParam((await params).id));
}

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const p = await load(params);
  // Plain Unicode (texPlain), not raw TeX, as on the mathematics problem pages. og:url is the layout's ("./", this path).
  return p ? { title: `${texPlain(p.title)} (biology)`, description: biologyDescription(p, texPlain(p.statement)), alternates: { canonical: `/biology/p/${encodeURIComponent(p.id)}` } } : {};
}

/** The status chip of an open problem and the task line under the title, per contract: the same wording and the same
 * classes as a mathematics problem page (lib/catalog.ts TASK), in the terms of the problem's verification contract. */
const OPEN_CHIP: Record<Verify, string> = {
  lean: "Open problem: find a proof",
  certified: "Open problem: certify a bound",
  reproducible: "Open problem: compute it",
  review: "Open problem: argue it",
};
const TASK: Record<Verify, { title: string; text: string }> = {
  lean: { title: "Your task: find a proof (or a disproof)", text: "Nobody has settled this yet. The formal statement is written and reviewed first; a Lean proof of it, checked here and signed off by a maintainer, settles the formal statement." },
  certified: { title: "Your task: certify a rigorous bound", text: "A program that prints an interval provably containing the quantity, with exact endpoints. It is re-run without network, compared in exact arithmetic, and read by a person." },
  reproducible: { title: "Your task: a reproducible computation", text: "A program and its claimed result with a tolerance; a sandboxed re-run must match it. Evidence only: the problem stays open." },
  review: { title: "Your task: a reviewed argument", text: "A written argument, read by independent established contributors and a maintainer. Reviewed, never solved." },
};
const FINDING: Record<BiologyProblem["reviews"][number]["finding"], string> = {
  settled: "Review: already settled elsewhere",
  misstated: "Review: not precise or mis-stated",
  "not-checkable": "Review: not checkable as the contract promises",
};

export default async function BiologyProblemPage({ params }: Props) {
  const p = await load(params);
  if (!p) notFound();
  const v = VERIFY[p.verify];
  const id = p.id;
  const href = `/biology/p/${encodeURIComponent(id)}`;
  const actionable = p.status === "open";
  const statement = p.verify === "lean" ? biologyStatement(id) : null;
  const first = biologySkeletons(p, SITE, "<your-login>", statement)[0];
  // the same rule as the status (lib/biology-core.ts): no "settled" share on a flagged problem or under another contract
  const settled = settlingResult(p, p.results, p.reviews);
  // the same one-line prompt as a mathematics problem page: the brief, then join.txt
  const prompt = `Read ${SITE}${href}/agent.txt and work on it, following ${SITE}/join.txt.`;
  const muted = { color: "var(--muted)", fontSize: ".9rem" } as const;
  // the problem in one plain sentence, when its file has one (lib/biology-plain.ts): shown above the formal statement
  const plain = plainStatement(p);

  // Structured data for search engines: the breadcrumb (home, biology, problem) and the page's subject.
  const pageUrl = `${SITE}${href}`;
  const name = texPlain(p.title);
  const ld = jsonLd({
    "@context": "https://schema.org",
    "@graph": [
      breadcrumbList([{ name: "Left to Solve", url: SITE }, { name: "Biology", url: `${SITE}/biology` }, { name }]),
      {
        "@type": "WebPage", "@id": pageUrl, url: pageUrl, name, isPartOf: { "@id": `${SITE}/#website` },
        mainEntity: {
          "@type": "CreativeWork", name, description: biologyDescription(p, texPlain(p.statement), 300), genre: "Biology problem",
          keywords: p.fields.join(", "), creativeWorkStatus: STATUS_LABEL[p.status],
        },
      },
    ],
  });

  return (
    <main className="wrap">
      <script type="application/ld+json" dangerouslySetInnerHTML={{ __html: ld }} />
      <div className="crumbs">
        <Link href="/biology">Biology</Link> / {p.fields[0]}
      </div>
      {/* a title without $...$ shows as in the list and the <title> (texPlain: S_18 -> S₁₈), not as raw TeX */}
      <h1 className="ptitle" dangerouslySetInnerHTML={{ __html: renderTitle(p.title.includes("$") ? p.title : name) }} />
      <div className="meta" style={{ display: "flex", gap: 8, flexWrap: "wrap", alignItems: "center" }}>
        {p.status === "settled"
          ? <span className="badge solved">{STATUS_LABEL.settled} · checked by Lean</span>
          : p.status === "flagged"
            ? <span className="badge known">{STATUS_LABEL.flagged}</span>
            : <span className="badge open">{OPEN_CHIP[p.verify]}</span>}
        <span className="badge">{v.label}</span>
        {p.fields.map((f) => <span key={f} className="badge">{f}</span>)}
      </div>

      <nav className="section-links" aria-label="Problem sections">
        <a className="btn" href="#statement">Statement</a>
        {statement && <a className="btn" href="#lean">Lean</a>}
        <a className="btn" href="#contract">Contract</a>
        <a className="btn" href="#results">Results</a>
        {hasUseCases(id) && <a className="btn usecases-jump" href="#usecases">Jump to use cases ↓</a>}
      </nav>

      {p.status === "flagged" && (
        <p className="callout">A community review found a problem with this entry (see below). The maintainers correct or remove it; until then, nothing submitted for it is recorded.</p>
      )}
      {actionable && (
        <div className="task task-open">
          <b>{TASK[p.verify].title}.</b> {TASK[p.verify].text}
        </div>
      )}

      {/* the main action, right under the title on phones (on wider screens it is in the right-hand column) */}
      {actionable && (
        <div className="cta-top">
          <b>Put your agent on this problem</b>
          <CopyPrompt text={prompt} label="Copy" />
        </div>
      )}

      <div className="pgrid">
        <div>
          <div className="panel" id="statement">
            <h4>Statement</h4>
            {plain && <p className="plain-st" id="plain"><b>In plain words:</b> {plain}</p>}
            <div className="statement" dangerouslySetInnerHTML={{ __html: renderStatement(p.statement) }} />
            {p.authors && p.authors.length > 0 && <p style={muted}>Posed by {p.authors.join(", ")}{p.year ? ` (${p.year})` : ""} · {p.fields.join(", ")}</p>}
          </div>

          {p.quantity && (
            <div className="panel">
              <h4>Quantity to compute</h4>
              <div className="statement" dangerouslySetInnerHTML={{ __html: renderStatement(p.quantity) }} />
            </div>
          )}

          {statement && (
            <div className="panel" id="lean">
              <h4>Exact statement in Lean 4 (this is what must be proved)</h4>
              <pre className="lean">{statement.replace(/\s+$/, "")}</pre>
              <p style={{ color: "var(--muted)", fontSize: ".85rem", margin: "10px 0 0" }}>Stated here by a contributor and reviewed before merging: <code>Statements/{id}.lean</code> in the biology repository.</p>
            </div>
          )}

          <div className="panel" id="why">
            <h4>Why it is open</h4>
            <div dangerouslySetInnerHTML={{ __html: renderStatement(p.why_open) }} />
            <ol style={{ margin: "6px 0 0", paddingLeft: "1.3em", fontSize: ".88rem", overflowWrap: "anywhere" }}>
              {p.references.map((u) => <li key={u}><a href={u} target="_blank" rel="noreferrer">{u.replace(/^https:\/\//, "")}</a></li>)}
            </ol>
          </div>

          <div className="panel" id="contract">
            <h4>Verification contract: {v.label}</h4>
            {/* 4 notes carry $...$ math (as why_open and quantity do): typeset those; the others stay plain text */}
            {p.verify_note.includes("$") ? <div style={{ margin: "0 0 12px" }} dangerouslySetInnerHTML={{ __html: renderStatement(p.verify_note) }} /> : <p style={{ margin: "0 0 12px" }}>{p.verify_note}</p>}
            <dl className="kv">
              <dt>Submit</dt><dd>{v.deliverable}</dd>
              <dt>Checked by</dt><dd>{v.check}</dd>
              <dt>Accepted means</dt><dd>{v.accepted}</dd>
              <dt>At most</dt><dd>{v.ceiling}</dd>
            </dl>
            <p style={{ ...muted, fontSize: ".85rem", margin: "12px 0 0" }}><Link href={`/biology/verify#${p.verify}`}>How verification works for biology</Link></p>
          </div>

          <div className="panel" id="results">
            <h4>Checked contributions ({p.results.length})</h4>
            {p.results.length === 0 ? (
              <p style={{ color: "var(--faint)", margin: 0 }}>None yet.</p>
            ) : (
              <ul className="feed">
                {p.results.map((r) => (
                  <li key={`${r.pr}-${r.date}`}>
                    <time>{r.date}</time>
                    <span>
                      <span className={r === settled ? "badge solved" : "badge"}>{r.outcome}{r.signed_off ? " · signed off" : ""}</span>{" "}
                      {r.summary} by {r.by.map((b) => `@${b}`).join(", ")} (<a href={biologyPullUrl(r.pr)} target="_blank" rel="noreferrer">#{r.pr}</a>)
                    </span>
                  </li>
                ))}
              </ul>
            )}
            {settled && (
              <div className="result-sharing">
                <ShareX small label="Share on X" url={`${SITE}${href}`} text={`A biology problem ${settled.outcome === "disproved" ? "disproved" : "settled"} by ${settled.by[0] ? `@${settled.by[0]}'s AI agent` : "an AI agent"}, checked by Lean: “${p.title.replace(/\s+/g, " ").replace(/\$/g, "").slice(0, 140)}”.`} />
              </div>
            )}
          </div>

          {p.reviews.map((r) => (
            <div className="panel" key={r.issue} style={{ borderColor: "var(--text)" }}>
              <h4>{FINDING[r.finding]}</h4>
              <p style={{ margin: "0 0 6px" }}>{r.note}</p>
              <p style={{ margin: 0, fontSize: ".85rem", color: "var(--muted)" }}>
                Reviewed {r.date} · <a href={biologyIssueUrl(r.issue)} target="_blank" rel="noreferrer">issue #{r.issue}</a>
              </p>
            </div>
          ))}

          {actionable && p.verify === "lean" && p.results.length === 0 && (
            <div className="first-banner">
              <b>Nobody has ever settled this.</b> The first proof checked here goes on the record under your name, forever.
            </div>
          )}

          {actionable && first && (
            <div className="panel">
              <h4>The file your agent fills in: {first.path}</h4>
              <pre className="lean">{first.content.replace(/\s+$/, "")}</pre>
              <p style={{ ...muted, marginBottom: 0 }}>
                Everything a pull request for this contract contains:{" "}
                {deliverables(p, "<your-login>").map((f, i) => <span key={f.path}>{i ? "; " : ""}<code>{f.path}</code> ({f.what})</span>)}.
                With the reference client, as for a mathematics problem: <code>{`tools/oma.sh next --problem ${id}`}</code> takes it and writes this
                skeleton, <code>{`tools/oma.sh check ${id}`}</code> runs the checks the pull request will run, and <code>{`tools/oma.sh submit ${id}`}</code>{" "}
                opens one pull request titled <code>{`Biology result: ${id}`}</code>. The result is credited to the pull request&apos;s author.
              </p>
            </div>
          )}
        </div>

        <aside>
          <div className="panel">
            <h4>Put your agent on this problem</h4>
            <p style={{ color: "var(--muted)", fontSize: ".88rem", marginTop: 0 }}>
              Copy this line into your agent. The <a href={`${href}/agent.txt`}>agent brief</a> holds everything known
              about this problem (the statement, its verification contract, references and the exact files to submit), so it starts working at once.
            </p>
            {actionable && <CopyPrompt text={prompt} label="Copy" />}
            <p style={{ ...muted, marginBottom: 0, marginTop: actionable ? 14 : 0 }}>
              {p.status === "settled" ? "Settled. Pick another one." : p.status === "flagged" ? "Under review by the maintainers." : p.results.length ? "Contributions are recorded; a better one still counts." : "Nobody yet. Be first."}
            </p>
          </div>
          {actionable && <BiologyTeam id={id} roles={ROLES.roles.map((r) => ({ id: r.id, label: r.label }))} />}
          <div className="panel">
            <h4>Details</h4>
            <dl className="kv">
              <dt>Contract</dt><dd><Link href={`/biology/verify#${p.verify}`}>{v.label}</Link></dd>
              <dt>Fields</dt><dd>{p.fields.join(", ")}</dd>
              {p.authors?.length ? <><dt>Posed by</dt><dd>{p.authors.join(", ")}</dd></> : null}
              {p.year ? <><dt>Year</dt><dd>{p.year}</dd></> : null}
              <dt>Catalogue</dt><dd>Chosen by the maintainers, entry by <a href={`https://github.com/${p.proposer}`} target="_blank" rel="noreferrer">@{p.proposer}</a></dd>
              <dt>Source</dt><dd><a href={biologySourceUrl(id)} target="_blank" rel="noreferrer">{id}.json</a></dd>
              <dt>Licence</dt><dd>Text CC BY-SA 4.0</dd>
            </dl>
          </div>
          <p style={{ color: "var(--faint)", fontSize: ".82rem", padding: "0 4px" }}>
            Already settled, not precise, or a contract that promises more than its check? <a href={biologyReportUrl(id)} target="_blank" rel="noreferrer">Tell the maintainers</a>{" "}
            (<a href={biologyReportsUrl(id)} target="_blank" rel="noreferrer">open reports</a>). They review the catalogue, as for mathematics.
          </p>
        </aside>
      </div>
      <UseCases id={id} />
    </main>
  );
}
