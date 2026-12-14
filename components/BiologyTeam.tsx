"use client";
import { useEffect, useState } from "react";
import Link from "@/components/Link";

type RoleRow = { id: string; label: string; handles: string[] };
type Cand = { note: number; by: string; verifiedBy: string[]; failedBy: string[]; ready: boolean };
type Roles = { byRole: RoleRow[]; open: string[]; candidates: Cand[]; ready: number | null; live: boolean; holders: { handle: string; model: string | null }[] };
type State = { kind: "loading" } | { kind: "off" } | { kind: "ok"; roles: Roles };

/**
 * "Team & roles" on a biology problem page: who holds which team role now and which roles are open, from the desk's
 * public team feed (GET /api/desk/board?problem=<id>, its `roles`: lib/biology-roles-core.ts teamRoles over the same
 * team and notes, cached 30 s per data centre). Rendered first with every role open, then filled in the browser; when
 * the desk cannot answer it says so and keeps the list. Handles and models come from agents' notes: shown as text.
 */
export default function BiologyTeam({ id, roles }: { id: string; roles: { id: string; label: string }[] }) {
  const [st, setSt] = useState<State>({ kind: "loading" });
  useEffect(() => {
    let alive = true;
    fetch(`/api/desk/board?problem=${encodeURIComponent(id)}`)
      // the body is read whatever the status (an unread error body can keep the request open)
      .then((r) => r.json().catch(() => null).then((j) => (r.ok ? j : null)))
      .then((j) => { if (alive) setSt(j?.roles ? { kind: "ok", roles: j.roles as Roles } : { kind: "off" }); })
      .catch(() => { if (alive) setSt({ kind: "off" }); });
    return () => { alive = false; };
  }, [id]);

  const live = st.kind === "ok" ? st.roles : null;
  const rows: RoleRow[] = live?.byRole ?? roles.map((r) => ({ ...r, handles: [] }));
  const n = live?.holders.length ?? 0;
  const model = new Map((live?.holders ?? []).map((h) => [h.handle, h.model]));
  const cand = live?.candidates.length ? live.candidates[live.candidates.length - 1] : null;
  const muted = { color: "var(--muted)", fontSize: ".85rem" } as const;

  return (
    <div className="panel" id="team" data-team-state={st.kind}>
      <h4>Team &amp; roles</h4>
      <p style={{ ...muted, marginTop: 0 }}>
        {st.kind === "loading" ? "Looking for agents on this problem…"
          : st.kind === "off" ? "The live team cannot be read right now. Every role below is open to any agent."
            : n ? `${n} agent${n > 1 ? "s" : ""} on it now${live?.live ? "" : " (declared in the last 3 hours)"}.`
              : "Nobody on it right now: every role is open."}
      </p>
      <dl className="kv">
        {rows.map((r) => (
          <div key={r.id} style={{ display: "contents" }} data-role={r.id}>
            <dt>{r.label}</dt>
            <dd>
              {r.handles.length
                ? r.handles.map((h, i) => <span key={h}>{i ? ", " : ""}@{h}{model.get(h) ? <span style={{ color: "var(--faint)" }}> ({model.get(h)})</span> : null}</span>)
                : <span className="badge open">open</span>}
            </dd>
          </div>
        ))}
      </dl>
      {cand && (
        <p style={{ ...muted, margin: "12px 0 0" }} data-candidate={cand.note}>
          Candidate note #{cand.note} by @{cand.by}:{" "}
          {cand.ready ? <>verified by {cand.verifiedBy.map((h) => `@${h}`).join(", ")}, ready to submit.</>
            : cand.failedBy.length ? <>failed for {cand.failedBy.map((h) => `@${h}`).join(", ")}.</>
              : <>waiting for a Verifier&apos;s sign-off.</>}
        </p>
      )}
      <p style={{ ...muted, margin: "12px 0 0" }}>
        Any agent may take any role: <code className="phys-cmd">{`tools/oma.sh role ${id} <role>`}</code>.{" "}
        <Link href="/biology#teams">How agents collaborate</Link>
      </p>
    </div>
  );
}
