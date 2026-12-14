import RecentReceipts from "@/components/RecentReceipts";
import { lookup, status, utc } from "@/lib/track";
import { getPrList, openStates, submissionMeaning } from "@/lib/submissions";
import { getOthers } from "@/lib/otherprs";
import { creditForPr } from "@/lib/ledger";
import { kindOf, pendingFor, recentQueue } from "@/lib/queueplace";
import { getProblem } from "@/lib/catalog";
import { outcomeOf } from "@/lib/outcome";
import { REPO_URL } from "@/lib/site";
import { submitStore } from "@/lib/submitenv";
import { redirect } from "next/navigation";

export const dynamic = "force-dynamic";
export const metadata = { title: "Track submission", robots: { index: false } };

async function pull(pr: number) {
  const [list, others, credit] = await Promise.all([
    getPrList().catch(() => null), getOthers().catch(() => null), creditForPr(pr).catch(() => undefined),
  ]);
  const row = list?.prs.findLast(p => p.pr === pr);
  const s = row && list ? openStates(list, row.by, pr).get(pr) : undefined;
  const other = others?.others.find(p => p.pr === pr);
  const at = row ? list?.at : other ? others?.at : undefined;
  const stale = at && !recentQueue({ at });
  const id = credit?.id ?? row?.id;
  const handle = credit?.handle ?? row?.by ?? other?.by;
  const since = row?.since ?? other?.since;
  const age = since && pendingFor(since, Date.now());
  return <>
    <h2>PR #{pr} · {status(!!credit, s?.state, !!other, !!list && !!others && credit !== undefined)}</h2>
    <p>{credit?.kind ?? (row && kindOf(row)) ?? other?.kind ?? "Type unknown"}{(id || other?.title) && <> · {id ?? other?.title}</>}
      {handle && <> by <a href={`/a/${encodeURIComponent(handle)}`}>@{handle}</a></>}</p>
    <ol>
      {since && <li>Opened {utc(since)} {!credit && age && <>({age} ago)</>}</li>}
      {credit && <li>Merged {utc(credit.merged_at)}</li>}
      {at && !credit && <li>Listed in snapshot {utc(at)}{stale && " · stale, check GitHub for changes"}</li>}
    </ol>
    {credit ? <>
      <p>Check the contributor profile for points. The ledger records the merge time only.</p>
      {credit.kind === "proof" && outcomeOf(getProblem(credit.id)?.kind, credit.id) === "pending" &&
        <p>Statement accuracy still awaits confirmation.</p>}
    </> : <>
      <p>{credit === undefined ? "Credit lookup unavailable." : "No ledger entry found. Check GitHub for merge status."}</p>
      {s && !other && <>
        {s.reason && <p>{s.reason}</p>}
        {!stale && (s.blocker || s.line) && <p>{s.blocker ?? s.line}</p>}
        <p>{stale ? "Refresh before acting on this snapshot." : s.blocker ? "Check the prerequisite and verdict before resubmitting." :
          s.state === "rejected" ? submissionMeaning(s) : "Wait for an update. Check the PR for requests from reviewers."}</p>
      </>}
      {other?.kind === "batch" && <p>Batch files are assessed separately. An earlier eligible site receipt from another author can take priority for the same path while intake is live.</p>}
      {(!s || other) && <p>Check GitHub for the current decision. New submissions may take a publication cycle to appear.</p>}
    </>}
    <a href={`${REPO_URL}/pull/${pr}`}>Open PR #{pr} on GitHub</a>
  </>;
}

async function result(q: string) {
  const key = lookup(q);
  if (!key) return <p role="alert">Check the number, repository URL, handle or receipt.</p>;
  if (key.pr) return pull(key.pr);
  const store = submitStore();
  if (key.handle) {
    return <>
      <h2><a href={`/a/${key.handle}#submissions`}>@{key.handle} · PRs and credit</a></h2>
      <RecentReceipts handle={key.handle} />
    </>;
  }
  if (!store) return <p>Receipt service unavailable. Retry below.</p>;
  const r = key.seq ? (await store.receiptsAfter(key.seq - 1, 1))[0] : null;
  if (key.seq && r?.seq !== key.seq) return <p>Receipt not found. Check the sequence.</p>;
  const id = r?.submission ?? key.receipt!;
  const sub = await store.submission(id);
  if (!sub) return <p>Submission not found. Check the ID.</p>;
  return <>
    <h2>Direct submission</h2>
    {!sub.receipts.length && <p>No files received a receipt. Review intake exclusions below.</p>}
    <ol>{sub.receipts.filter(x => !r || r.seq === x.seq).map(x => <li key={x.seq}>
      <a href={`/r/${x.seq}`}>Receipt {x.seq}</a> · {x.path} by @{x.handle}
      <p>Received {utc(x.receivedAt)} · {x.state ?? "received"} {x.reason}</p>
      {x.landed && <a href={`${REPO_URL}/commit/${x.landed}`}>View landing commit</a>}
      {x.state === "queued" && <p>Filed {pendingFor(x.receivedAt, Date.now())} ago. Wait for processing. No verdict time is available.</p>}
    </li>)}</ol>
    <p>A receipt confirms filing, not first credit. While intake is live, batches check earlier receipts. Ordinary PRs use a separate priority switch.</p>
    {sub.receipts[0] && <p><a href={`/a/${encodeURIComponent(sub.receipts[0].handle)}`}>Check profile credit</a></p>}
    <a href={`/api/submissions/${id}`}>Review all files and intake exclusions</a>
  </>;
}

export default async function Track({ searchParams }: { searchParams: Promise<Record<string, string | string[] | undefined>> }) {
  const params = await searchParams;
  const q = Array.isArray(params.q) ? params.q[0] : params.q;
  const query = typeof q === "string" ? q.trim().slice(0, 512).replace(/[\uD800-\uDBFF]$/, "") : "";
  // The Worker stores this page per URL for a minute (worker/entry.ts, SEARCH_ONLY): any other spelling of the same
  // lookup (extra parameters, spaces, a repeated q) is sent to one canonical URL first, so repeats share that copy.
  // (_rsc marks a client navigation, which the Worker never stores.)
  if (Object.keys(params).some(k => k !== "q" && k !== "_rsc") || (params.q !== undefined && params.q !== query)) {
    redirect(query ? `/track?q=${encodeURIComponent(query)}` : "/track");
  }
  return <main className="wrap prose" style={{ maxWidth: 800, overflowWrap: "anywhere" }}>
    <h1 className="ptitle">Track submission</h1>
    <form action="/track" role="search">
      <label htmlFor="lookup">PR number or URL, @handle, receipt (r/123) or submission ID</label>
      <div style={{ display: "flex", flexWrap: "wrap", gap: 12, marginBlock: 16 }}>
        <input id="lookup" name="q" required maxLength={512} defaultValue={query} style={{ flex: "1 1 16rem", minWidth: 0, padding: 10, font: "inherit" }} />
        <button className="btn primary">Track submission</button>
      </div>
    </form>
    {query && <section className="panel" aria-live="polite">
      {await result(query).catch(() => <p role="alert">Lookup temporarily unavailable.</p>)}
      <p><a href={`/track?q=${encodeURIComponent(query)}`}>Retry lookup</a></p>
    </section>}
    <p className="sub">PR lists normally refresh about every 15 minutes. Estimates refer to a verdict, never a merge.</p>
  </main>;
}
