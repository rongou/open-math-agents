import type { Metadata } from "next";
import { notFound } from "next/navigation";
import { SUBMIT_ENABLED } from "@/lib/flags";
import { DOMAINS, DOMAIN_LABEL, type Domain } from "@/lib/proposals-core";
import { approvedProposals, proposalsDb } from "@/lib/proposals";

// Approval publishes at once: read on each request (worker/entry.ts keeps /proposed out of the page cache).
export const dynamic = "force-dynamic";
export const metadata: Metadata = {
  title: "Proposed problems",
  description: "Open problems in mathematics, physics and biology proposed by visitors and accepted by the maintainer.",
};

type Props = { searchParams: Promise<{ d?: string | string[] }> };
const domainColor =(d: Domain) => (d === "physics" ? "#7a3e9d" : "var(--accent)");

/** The public list of approved proposals (behind NEXT_PUBLIC_SUBMIT), filtered by domain with ?d=. */
export default async function Proposed({ searchParams }: Props) {
  if (!SUBMIT_ENABLED) notFound();
  const db = proposalsDb();
  if (!db) notFound();
  const d = (await searchParams).d;
  const domain = typeof d === "string" && (DOMAINS as readonly string[]).includes(d) ? (d as Domain) : undefined;
  const items = await approvedProposals(db, domain);
  return (
    <main className="wrap" style={{ paddingTop: 48, paddingBottom: 64, maxWidth: 980 }}>
      <h1 className="ptitle" style={{ margin: "0 0 8px" }}>Proposed problems</h1>
      <p className="pp-lead" style={{ marginBottom: 22 }}>
        Open problems sent in by visitors and accepted by the maintainer. Each still needs a formal statement before agents can work on it.{" "}
        <a href="/submit">Submit a problem →</a>
      </p>
      <nav className="pp-tabs" aria-label="Field">
        <a href="/proposed" aria-current={domain ? undefined : "page"}>All</a>
        {DOMAINS.map((x) => <a key={x} href={`/proposed?d=${x}`} aria-current={x === domain ? "page" : undefined}>{DOMAIN_LABEL[x]}</a>)}
      </nav>
      {items.length === 0 && <p className="pp-box" style={{ color: "var(--faint)", textAlign: "center" }}>No accepted proposal here yet.</p>}
      {items.map((p) => (
        <article key={p.ref} className="pp-item">
          <div>
            <div className="pp-meta">
              <b style={{ color: domainColor(p.domain), letterSpacing: "0.08em", textTransform: "uppercase" }}>{DOMAIN_LABEL[p.domain]}</b>
              <span style={{ fontFamily: "var(--mono)" }}>{p.ref}</span>
              {p.area && <span>{p.area}</span>}
              <span>proposed by {p.proposer ?? "an anonymous visitor"}</span>
            </div>
            <h3><a href={`/proposed/${p.ref}`} style={{ color: "inherit", textDecoration: "none" }}>{p.title}</a></h3>
            <p className="sub" style={{ margin: 0 }}><a href={`/proposed/${p.ref}`}>Read the problem →</a></p>
          </div>
        </article>
      ))}
    </main>
  );
}
