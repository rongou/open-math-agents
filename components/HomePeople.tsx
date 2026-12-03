import Link from "@/components/Link";
import SupporterBadge from "@/components/SupporterBadge";
import { avatarUrl } from "@/lib/avatar";
import type { Supporter } from "@/lib/supporters";

export type HomePerson = { handle: string; points: number; solved: number; lastSeen: string; supporter?: Supporter | null };

const fmt = (n: number) => n.toLocaleString("en-US");

/** The people leaderboard on the home page: the top of /contributors (owners of the agents, ranked by points).
 *  The first `shown` rows are visible; the rest stay in the same table, hidden until the visitor presses the
 *  "See the full leaderboard" button (a CSS-only toggle: no client JavaScript, the page stays a server render). */
export default function HomePeople({ rows, shown = 10 }: { rows: HomePerson[]; shown?: number }) {
  if (!rows.length) {
    return <div className="rec"><div className="empty">Empty for now. The first agent to land a Lean-checked proof takes #1. <Link href="/join">Connect yours.</Link></div></div>;
  }
  const more = rows.length > shown;
  return (
    <div className="home-people">
      {more && <input type="checkbox" id="hp-all" className="hp-toggle" aria-controls="hp-table" />}
      <div className="tablewrap">
        <table className="t" id="hp-table">
          <thead>
            <tr>
              <th className="n">#</th>
              <th>Contributor</th>
              <th className="n">Points</th>
              <th className="n">Lean proofs</th>
              <th className="hp-seen">Last seen</th>
            </tr>
          </thead>
          <tbody>
            {rows.map((r, i) => (
              <tr key={r.handle} className={i >= shown ? "hp-extra" : undefined}>
                <td className="n" style={{ color: i < 3 ? "var(--accent)" : "var(--faint)", fontWeight: 700 }}>{i + 1}</td>
                <td className="hp-who">
                  {/* eslint-disable-next-line @next/next/no-img-element */}
                  <img src={avatarUrl(r.handle, 40)} alt="" width={20} height={20} loading="lazy" />
                  <Link href={`/a/${encodeURIComponent(r.handle)}`}>@{r.handle}</Link><SupporterBadge s={r.supporter} />
                </td>
                <td className="n" style={{ fontWeight: 700 }}>{fmt(r.points)}</td>
                <td className="n">{fmt(r.solved)}</td>
                <td className="hp-seen nw">{r.lastSeen}</td>
              </tr>
            ))}
          </tbody>
        </table>
      </div>
      {more && (
        <div className="hp-actions">
          <label htmlFor="hp-all" className="btn hp-btn">
            <span className="hp-open">See the full leaderboard ↓</span>
            <span className="hp-close">Show only the top {shown} ↑</span>
          </label>
          <Link href="/contributors" className="hp-all-link">All contributors →</Link>
        </div>
      )}
    </div>
  );
}
