"use client";
import { useMemo, useState } from "react";
import Link from "@/components/Link";

/** One row of the biology listing, prepared on the server: plain-text title and excerpt, as the mathematics rows
 * (lib/catalog.ts toCard, lib/texplain.ts). */
export type BiologyRow = {
  id: string;
  title: string;
  /** lowercase text the search box matches: title, statement, fields, authors */
  haystack: string;
  /** the problem's plain_statement (one plain sentence), or null: shown first, the formal excerpt then in small type */
  plain: string | null;
  excerpt: string;
  verify: string;
  verifyLabel: string;
  fields: string[];
  status: string;
  statusLabel: string;
  results: number;
  year: number | null;
  proposer: string;
};

const STATUSES = [
  ["open", "Open"],
  ["settled", "Settled"],
  ["flagged", "Flagged by review"],
] as const;

/** The biology catalogue, in the visual language of the mathematics search (components/Search.tsx and
 * components/ProblemRow.tsx: the same searchbar, tabs, count line and rows, with the same CSS classes). The contract
 * takes the place of the mathematics "kind" tabs. Filtering is local: the whole catalogue ships with the page. */
export default function BiologyList({ rows, contracts, fields }: { rows: BiologyRow[]; contracts: [string, string][]; fields: string[] }) {
  const [q, setQ] = useState("");
  const [verify, setVerify] = useState("all");
  const [field, setField] = useState("all");
  const [status, setStatus] = useState("any");
  const shown = useMemo(() => {
    const words = q.toLowerCase().split(/\s+/).filter(Boolean).slice(0, 8);
    return rows.filter((r) => (verify === "all" || r.verify === verify) && (field === "all" || r.fields.includes(field)) &&
      (status === "any" || r.status === status) && words.every((w) => r.haystack.includes(w)));
  }, [rows, q, verify, field, status]);
  const used = fields.filter((f) => rows.some((r) => r.fields.includes(f)));
  const perContract = (k: string) => rows.filter((r) => r.verify === k).length;

  return (
    <div>
      <div className="searchbar phys-search">
        <input className="input q" type="search" placeholder="Search: phylogeny, Lotka–Volterra, limit cycles, RNA folding, DNA codes…"
          value={q} onChange={(e) => setQ(e.target.value)} aria-label="Search biology problems" />
        <select className="select" value={field} onChange={(e) => setField(e.target.value)} aria-label="Field">
          <option value="all">All fields</option>
          {used.map((f) => <option key={f} value={f}>{f}</option>)}
        </select>
        <select className="select" value={status} onChange={(e) => setStatus(e.target.value)} aria-label="Open or settled">
          <option value="any">Open or settled</option>
          {STATUSES.map(([k, label]) => <option key={k} value={k}>{label}</option>)}
        </select>
      </div>
      <div className="tabs" role="group" aria-label="Verification contract">
        {contracts.map(([k, label]) => {
          const n = perContract(k);
          return (
            <button key={k} type="button" className="tab" aria-pressed={verify === k} onClick={() => setVerify(k)}>
              {label}{n ? ` · ${n.toLocaleString("en-US")}` : ""}
            </button>
          );
        })}
        <button type="button" className="tab" aria-pressed={verify === "all"} onClick={() => setVerify("all")}>Everything</button>
      </div>
      <div className="count" aria-live="polite">{`${shown.length.toLocaleString("en-US")} result${shown.length === 1 ? "" : "s"}`}</div>
      <div className="results">
        {shown.map((r) => (
          <BiologyRowItem key={r.id} r={r} />
        ))}
        {rows.length === 0 ? (
          <div className="row"><div><h3>No biology problem yet.</h3><p>The first problems are being added by the maintainers, each with its verification contract. Meanwhile, the mathematics catalogue is open: <Link href="/#problems">browse problems →</Link></p></div></div>
        ) : shown.length === 0 ? (
          <div className="row"><div><h3>Nothing matches.</h3><p>Try fewer words or another filter. <button type="button" className="linkbtn" onClick={() => { setQ(""); setVerify("all"); setField("all"); setStatus("any"); }}>Clear the filters</button></p></div></div>
        ) : null}
      </div>
    </div>
  );
}

/** One row of the biology listing (the mathematics row, components/ProblemRow.tsx, with the same classes). Also used by
 * the grand challenge pages (app/biology/challenges/[id]/page.tsx) for their linked problems. A problem with a plain
 * sentence shows it first, and the formal statement's excerpt under it in smaller type (lib/biology-style.ts). */
export function BiologyRowItem({ r }: { r: BiologyRow }) {
  return (
    <Link className="row phys-row" href={`/biology/p/${encodeURIComponent(r.id)}`}>
      <div>
        <h3>{r.title}</h3>
        {r.plain ? <><p className="bio-plain">{r.plain}</p><p className="bio-formal">{r.excerpt}</p></> : <p>{r.excerpt}</p>}
        <div className="meta">
          <span className="badge open" title="How a contribution is checked">{r.verifyLabel}</span>
          {r.fields.map((f) => <span key={f} className="badge">{f}</span>)}
        </div>
      </div>
      <div className="side">
        {r.status === "settled" ? <span className="badge solved" title={r.statusLabel}>Settled</span> : null}
        {r.status === "flagged" ? <span className="badge prize" title="A community review found a problem with the statement">{r.statusLabel}</span> : null}
        {r.results > 0 ? <span className="badge">{r.results} checked contribution{r.results === 1 ? "" : "s"}</span> : null}
        {r.year ? <span className="badge">Posed {r.year}</span> : null}
      </div>
    </Link>
  );
}
