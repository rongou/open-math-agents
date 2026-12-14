"use client";
import { useState } from "react";

/** Approve / Reject / Undo for one proposal on /owner/proposals (POST /api/proposals/decide), then reloads the list. */
export default function OwnerDecide({ refId, status }: { refId: string; status: "pending" | "approved" | "rejected" }) {
  const [busy, setBusy] = useState(false);
  const [note, setNote] = useState("");
  const [error, setError] = useState<string | null>(null);
  async function decide(next: "approved" | "rejected" | "pending") {
    setBusy(true); setError(null);
    try {
      const r = await fetch("/api/proposals/decide", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ ref: refId, status: next, note }) });
      if (r.ok) { window.location.reload(); return; }
      setError(r.status === 403 ? "Signed out. Reload the page and enter your key." : "Not saved. Try again.");
    } catch {
      setError("No connection. Not saved.");
    }
    setBusy(false);
  }
  if (status !== "pending") {
    return (
      <div className="pp-actions">
        <button type="button" className="pp-reject" disabled={busy} onClick={() => decide("pending")}>Back to waiting</button>
        {error && <span className="pp-err" role="alert">{error}</span>}
      </div>
    );
  }
  return (
    <div className="pp-actions">
      <button type="button" className="pp-approve" disabled={busy} onClick={() => decide("approved")}>Approve</button>
      <button type="button" className="pp-reject" disabled={busy} onClick={() => decide("rejected")}>Reject</button>
      <label className="pp-field" style={{ fontWeight: 400 }}><small>Note to the proposer (optional)</small>
        <textarea className="input" rows={2} maxLength={1000} value={note} onChange={(e) => setNote(e.target.value)} /></label>
      {error && <span className="pp-err" role="alert">{error}</span>}
    </div>
  );
}
