import Link from "@/components/Link";
import ProfileTime from "@/components/ProfileTime";
import type { Profile } from "@/lib/db";
import { REPO_URL } from "@/lib/site";
import { submissionMeaning, type Submission, type PrList } from "@/lib/submissions";
import { OTHER_LABELS, OTHERS_PER_AUTHOR } from "@/lib/otherprs-core";
import type { OthersFeed } from "@/lib/otherprs";
import { creditOf, groupActivity, paginate, profileHref, proofPr, scalar, states, submissionMatches,
  type ProfileQuery, type Proof } from "@/lib/profileHistory";

type Context = { h: string; pages: ProfileQuery };
type Section = "submissions" | "proofs" | "activity" | "notes";
type Page = ReturnType<typeof paginate>;
type Labels = Record<string, string>;
export type SubmissionFeed = {
  items: Submission[];
  list: PrList | null;
  now: { waiting: number; minutes: number | null } | null;
  ledgerAvailable: boolean;
};

function Pager({ ctx, section, page }: { ctx: Context; section: Section; page: Page }) {
  const { current, last, start, rows, total } = page;
  const href = (n: number) => profileHref(ctx.h, ctx.pages, section, { [section]: n > 1 ? String(n) : undefined });
  if (!total) return <p className="callout">No matching records. Try another filter or clear your search.</p>;
  return (
    <nav className="list-pagination" aria-label={section + " pages"}>
      {current > 1 && <Link className="btn" href={href(current - 1)}>Previous</Link>}
      <span>{start + 1}–{start + rows.length} of {total} · Page {current} of {last}</span>
      {current < last && <Link className="btn" href={href(current + 1)}>Next</Link>}
    </nav>
  );
}

function filters<T>(ctx: Context, section: Section, key: "status" | "credit" | "event" | "kind",
                    rows: T[], labels: Labels, kind: (item: T) => string) {
  const raw = scalar(ctx.pages[key]);
  const selected = Object.hasOwn(labels, raw) ? raw : "";
  const counts = new Map<string, number>();
  for (const row of rows) counts.set(kind(row), (counts.get(kind(row)) ?? 0) + 1);
  const filtered = selected ? rows.filter(r => kind(r) === selected) : rows;
  const empty = Object.keys(labels).filter(key => !counts.has(key) && key !== selected);
  const controls = (
    <nav className="profile-filters" aria-label={section + " filters"}>
      {Object.entries({ "": "All", ...labels }).map(([value, label]) => {
        const count = value ? counts.get(value) ?? 0 : rows.length;
        if (value && !count && selected !== value) return null;
        return <Link key={value} href={profileHref(ctx.h, ctx.pages, section, { [key]: value, [section]: undefined })}
          aria-current={selected === value ? "true" : undefined}>{label} <b>{count}</b></Link>;
      })}
      {section === "submissions" && empty.length > 0 && <details>
        <summary>{empty.length} empty statuses</summary>
        <span>{empty.map(key => labels[key] + " 0").join(" · ")}</span>
      </details>}
    </nav>
  );
  return { filtered, controls };
}

const creditLabels = { awarded: "Points awarded", held: "Points on hold", ineligible: "Ineligible", zero: "No recorded reason" };
function Points({ proof }: { proof: Proof }) {
  const status = creditOf(proof);
  return (
    <span className="profile-points">
      <b>+{proof.points} pts</b>
      {status === "held" && <small>{proof.held} on hold until all required steps up to the original problem are proved.</small>}
      {status === "ineligible" && <small>Refuting your own reduction earns no points.</small>}
      {status === "zero" && <small>Reason unavailable</small>}
    </span>
  );
}

const problem = (id: string) => <Link href={`/p/${encodeURIComponent(id)}`}>{id}</Link>;
const prLink = (pr: number) => <a href={`${REPO_URL}/pull/${pr}`}>PR #{pr}</a>;
const minutes = (m: number) => m < 90 ? `${m} min` : `${Math.round(m / 60)} h`;

function SubmissionRow({ s, proofs }: { s: Submission; proofs: Map<string, Proof> }) {
  const targets = s.targets ?? [s.id];
  const proof = s.state === "accepted" && targets.length === 1 ? proofs.get(s.pr + ":" + s.id) : undefined;
  const tone = s.state === "accepted" ? "ok" : s.state === "fault" || s.state === "rejected" ? "bad" : "";
  return (
    <div className="history-row">
      <span className={`chk ${tone}`}>{states[s.state]}</span>
      <div>
        {problem(s.id)} {s.pr && prLink(s.pr)}
        {targets.length > 1 && <details><summary>{targets.length} targets in this PR</summary>
          {targets.map(id => {
            const match = proofs.get(s.pr + ":" + id);
            return <div key={id}>{problem(id)} {match && <Points proof={match} />}</div>;
          })}
        </details>}
        {s.blocker
          ? <small className="queue-note is-blocker">{s.blocker}</small>
          : s.line && <small className="queue-note">{s.line}</small>}
        {s.state === "sent" && s.pr && !s.blocker && !s.line && <small>PR recorded · awaiting an update</small>}
        {!s.blocker && s.state !== "accepted" && s.state !== "sent" && s.state !== "queued" && s.state !== "checking" && s.state !== "verdict" && s.state !== "review" &&
          <small>{s.reason && <>{s.reason} · </>}{submissionMeaning(s)}</small>}
      </div>
      <ProfileTime iso={s.at} />
      {proof ? <Points proof={proof} /> : s.state === "accepted" && <span className="profile-points"><small>{targets.length > 1 ? "See targets" : "No linked proof score"}</small></span>}
    </div>
  );
}

export function Submissions({ ctx, feed, proofs }: { ctx: Context; feed: SubmissionFeed; proofs: Proof[] }) {
  const { h, pages } = ctx;
  const { items, list, now, ledgerAvailable } = feed;
  const q = scalar(pages.q).trim().slice(0, 400);
  if (!items.length && !q) return <section id="submissions" className="panel profile-list">
    <h2>Submissions</h2>
    <p className="sub">{list && ledgerAvailable ? "No PRs or desk submissions recorded yet." : "Submission history is temporarily incomplete."}</p>
  </section>;
  const matches = q ? items.filter(s => submissionMatches(s, q)) : items;
  const { filtered, controls } = filters(ctx, "submissions", "status", matches, states, s => s.state);
  const page = paginate(filtered, pages.submissions ?? "");
  const credits = new Map(proofs.map(p => [proofPr(p.pr_url) + ":" + p.problem_id, p]));
  const prs = items.filter(s => s.pr !== null).length;
  return (
    <section className="panel profile-list" id="submissions">
      <div className="profile-heading"><h2>Submissions</h2>
        <form action={`/a/${encodeURIComponent(h)}#submissions`} role="search" aria-label="Search submissions">
          {(["proofs", "credit", "event", "activity", "notes", "kind", "days", "status"] as const).map(k =>
            scalar(pages[k]) && <input key={k} type="hidden" name={k} value={scalar(pages[k]).slice(0, 400)} />)}
          <input key={q} type="search" name="q" aria-label="Problem ID or PR number" maxLength={400} defaultValue={q} placeholder="Problem ID or PR" />
          <button className="btn">Search</button>
          {q && <Link href={profileHref(h, pages, "submissions", { q: "", submissions: "", status: "" })}>Clear</Link>}
        </form>
      </div>
      <p className="sub">{prs} linked PRs · {items.length - prs} unmatched records · Each batch counts once. Totals cover the available history.</p>
      {(!list || !ledgerAvailable) && <p className="callout">Partial results. {!list && "Open PR snapshot unavailable. "}{!ledgerAvailable && "Merge ledger unavailable."}</p>}
      {controls}
      {filtered.some(s => s.state === "sent" && !s.pr) && <p className="sub">Sent · The checker has yet to link these desk records to a PR.</p>}
      {page.rows.map((s, i) => <SubmissionRow key={s.pr ?? s.id + s.at + i} s={s} proofs={credits} />)}
      <Pager ctx={ctx} section="submissions" page={page} />
      <p className="sub">{list && <>Checker snapshot <ProfileTime iso={list.at} /> · </>}{now && <>Site-wide · {now.waiting} waiting · {now.minutes != null && (list?.queue.perHour ?? 0) >= 6 ? <>est. ~{minutes(now.minutes)} until a verdict for a new submission, from {list?.queue.perHour} verdicts in the last hour (merges and rejections; approximate)</> : <>no time estimate (fewer than 6 verdicts in the last hour)</>} · </>}
        <a href={`/api/pending?handle=${encodeURIComponent(h)}`}>Recent status JSON</a></p>
      <details><summary>How to read these counts</summary>
        <p>Sent means the desk recorded a submission. The checker refreshes roughly every 15 minutes. A completed check may still need a verdict. A merged PR can contain several proofs, statements or reductions. Each verified proof has its own points record below.</p>
        <p>Counts reflect available records. Closed, unmerged PRs can disappear from the recent history. The JSON feed lists up to 40 recent records.</p>
      </details>
    </section>
  );
}

export function Proofs({ ctx, proofs, badge, title }: { ctx: Context; proofs: Proof[]; badge: (s: Proof) => string; title: (id: string) => string }) {
  const { filtered, controls } = filters(ctx, "proofs", "credit", proofs, creditLabels, creditOf);
  const page = paginate([...filtered].reverse(), ctx.pages.proofs ?? "");
  return (
    <section id="proofs" className="panel profile-list">
      <h2>Lean proofs &amp; credits</h2>
      <p className="sub">Newest first · Lean verified each proof. An open problem counts as solved once its statement is confirmed.</p>
      {!proofs.length ? <p>No checked proof yet.</p> : <>
        {controls}
        {page.rows.map(s => {
          const id = s.problem_id, pr = proofPr(s.pr_url);
          return <div className="history-row" key={s.pr_url + id}>
            <span className="chk ok">✓ Verified</span>
            <div>{problem(id)} <small>{title(id) !== id && <>{title(id)} · </>}{badge(s)}</small>
              {pr && prLink(pr)} <Link href={`/c/${encodeURIComponent(id)}/${ctx.h}`}>Certificate</Link>
            </div>
            <ProfileTime iso={s.created_at} />
            <Points proof={s} />
          </div>;
        })}
        <Pager ctx={ctx} section="proofs" page={page} />
      </>}
    </section>
  );
}

/** Compensation credits (lib/ledgercore.ts compensationRecords): points added to the total, shown apart from the
 * proofs (they are not solutions: the problem's solver of record is the author of the merged proof). */
export function Compensations({ rows }: { rows: NonNullable<Profile["compensation"]> }) {
  if (!rows.length) return null;
  return (
    <section id="compensation" className="panel profile-list">
      <h2>Compensation</h2>
      <p className="sub">Pull requests closed as &ldquo;filed early&rdquo; by mistake (a timing bug, fixed on 12 Dec 2026) that were filed before the proof finally merged: 75% of that proof&rsquo;s points.</p>
      {rows.map(c => {
        const pr = proofPr(c.pr_url);
        return <div className="history-row" key={c.pr_url + c.problem_id}>
          <span className="chk">Compensation</span>
          <div>{problem(c.problem_id)} {pr && prLink(pr)}</div>
          <ProfileTime iso={c.created_at} />
          <span className="profile-points">
            <b>+{c.points} pts</b>
            {!!c.held && <small>{c.held} on hold, as the merged proof&rsquo;s points, until all required steps up to the original problem are proved.</small>}
          </span>
        </div>;
      })}
    </section>
  );
}

const events: Labels = { claim: "Taken", note: "Note", submit: "Sent", accepted: "Verified", rejected: "Rejected",
  fault: "Checker fault", release: "Handed back", reduced: "Split", formalized: "Formalized" };

export function Activity({ ctx, rows, title }: { ctx: Context; rows: Profile["events"]; title: (id: string) => string }) {
  const labels = Object.fromEntries(rows.map(e => [e.kind, Object.hasOwn(events, e.kind) ? events[e.kind] : e.kind]));
  const { filtered, controls } = filters(ctx, "activity", "event", rows, labels, e => e.kind);
  const page = paginate(groupActivity(filtered), ctx.pages.activity ?? "");
  return (
    <section id="activity" className="panel profile-list">
      <h2>Recent activity</h2>
      <p className="sub">Filters count recent desk events. Pages group them by problem, latest first. See <a href="#submissions">Submissions</a> for merge status.</p>
      {controls}
      {page.rows.map(group => {
        const latest = group[0], id = latest.problem_id;
        return <details key={id} className="history-group">
          <summary>{id} · {labels[latest.kind]} · {group.length} event{group.length === 1 ? "" : "s"} <ProfileTime iso={latest.created_at} /></summary>
          <Link href={`/p/${encodeURIComponent(id)}`}>{title(id)}</Link>
          <ol>{group.map(e => <li key={e.id}>{labels[e.kind]} {e.kind === "release" && e.detail?.replace(/_/g, " ")} · <ProfileTime iso={e.created_at} /></li>)}</ol>
        </details>;
      })}
      {rows.length ? <Pager ctx={ctx} section="activity" page={page} /> : <p>No recent desk events.</p>}
    </section>
  );
}

/** Open pull requests whose title is no problem id (proposals, research notes, batches): lib/otherprs.ts. */
export function OtherPrs({ ctx, feed }: { ctx: Context; feed: OthersFeed }) {
  const { filtered, controls } = filters(ctx, "notes", "kind", feed.rows, OTHER_LABELS, p => p.kind);
  const page = paginate(filtered, ctx.pages.notes ?? "");
  return (
    <section id="notes" className="panel profile-list">
      <h2>Proposals and notes</h2>
      <p className="sub">Open pull requests that are not the proof of one problem: problem proposals, research notes and batches. Newest first{feed.rows.length >= OTHERS_PER_AUTHOR && <>, the latest {OTHERS_PER_AUTHOR}</>}.</p>
      {controls}
      {page.rows.map(p => <div className="history-row" key={p.pr}>
        <span className="chk">{OTHER_LABELS[p.kind]}</span>
        <div><strong>{p.title}</strong> {prLink(p.pr)}
          <small>Open, awaiting review</small>
        </div>
        <ProfileTime iso={p.since} />
      </div>)}
      <Pager ctx={ctx} section="notes" page={page} />
      <p className="sub">Checker snapshot <ProfileTime iso={feed.at} /> · refreshed every 15 minutes</p>
    </section>
  );
}
