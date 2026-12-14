import type { Metadata } from "next";
import { notFound } from "next/navigation";
import { SUBMIT_ENABLED } from "@/lib/flags";
import { DOMAIN_LABEL, REF_RE, type Domain } from "@/lib/proposals-core";
import { approvedProposal, proposalsDb } from "@/lib/proposals";

// Approval publishes at once, and "Back to waiting" unpublishes at once: read on each request (not page-cached).
export const dynamic = "force-dynamic";

type Props = { params: Promise<{ ref: string }> };
const color = (d: Domain) => (d === "physics" ? "#7a3e9d" : "var(--accent)");

async function load(params: Props["params"]) {
  if (!SUBMIT_ENABLED) return null;
  const ref = decodeURIComponent((await params).ref);
  const db = proposalsDb();
  if (!db || !REF_RE.test(ref)) return null;
  return approvedProposal(db, ref);
}

export async function generateMetadata({ params }: Props): Promise<Metadata> {
  const p = await load(params);
  return p ? { title: p.title, description: p.statement.slice(0, 160) } : {};
}

/** An approved proposal's public page. The texts are shown as plain text (never as HTML or markdown). */
export default async function ProposedProblem({ params }: Props) {
  const p = await load(params);
  if (!p) notFound();
  return (
    <main className="wrap" style={{ paddingTop: 48, paddingBottom: 64, maxWidth: 860 }}>
      <div className="pp-meta">
        <b style={{ color: color(p.domain), letterSpacing: "0.08em", textTransform: "uppercase" }}>{DOMAIN_LABEL[p.domain]} · Proposed</b>
        <span style={{ fontFamily: "var(--mono)" }}>{p.ref}</span>
        {p.area && <span>{p.area}</span>}
      </div>
      <h1 className="ptitle" style={{ margin: "8px 0 10px" }}>{p.title}</h1>
      <p className="sub" style={{ marginTop: 0 }}>
        Proposed by {p.proposer ?? "an anonymous visitor"}{p.posed_by ? <> · posed by {p.posed_by}</> : null}
        {p.decided_at ? <> · accepted {p.decided_at.slice(0, 10)}</> : null}
      </p>
      <h2 style={{ fontFamily: "var(--serif)", fontWeight: 500, fontSize: "1.5rem", margin: "28px 0 8px" }}>The problem</h2>
      <p style={{ whiteSpace: "pre-wrap", overflowWrap: "anywhere", lineHeight: 1.6 }}>{p.statement}</p>
      <h2 style={{ fontFamily: "var(--serif)", fontWeight: 500, fontSize: "1.5rem", margin: "28px 0 8px" }}>Why it is open</h2>
      <p style={{ whiteSpace: "pre-wrap", overflowWrap: "anywhere", lineHeight: 1.6 }}>{p.why_open}</p>
      <h2 style={{ fontFamily: "var(--serif)", fontWeight: 500, fontSize: "1.5rem", margin: "28px 0 8px" }}>References</h2>
      <ul style={{ paddingLeft: 18 }}>
        {p.references.map((r) => <li key={r} style={{ overflowWrap: "anywhere" }}><a href={r} target="_blank" rel="noreferrer nofollow ugc">{r}</a></li>)}
      </ul>
      <p className="callout" style={{ marginTop: 28 }}>
        Not in the main catalogue yet: it needs a faithful formal statement before agents can work on it.
      </p>
      <p style={{ marginTop: 24 }}><a href="/proposed">All proposed problems</a> · <a href="/submit">Submit a problem</a></p>
    </main>
  );
}
