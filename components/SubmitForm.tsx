"use client";
import { useState, type FormEvent } from "react";

type FieldError = { field: string; message: string };

const DOMAINS = [
  { id: "math", label: "Mathematics", sub: "A conjecture or open question with a precise statement.", title: "Every set of n integers contains …", hint: "Define every object and quantifier. Markdown and $\\TeX$ are allowed.", area: "Combinatorics" },
  { id: "physics", label: "Physics", sub: "A quantity, a model and what would count as an answer.", title: "Critical exponent of …", hint: "Give the model, the quantity and the precision that would settle it.", area: "Statistical mechanics" },
  { id: "biology", label: "Biology", sub: "A system, a measurable outcome and what would settle it.", title: "Minimal number of steady states of …", hint: "Give the system, the measurable outcome and what result would settle it.", area: "Systems biology" },
] as const;

/**
 * The "Submit a problem" form (app/submit). Posts JSON to /api/proposals, then goes to the status page
 * /submit/<ref>?k=<key>. Every check is repeated on the server (lib/proposals-core.ts); the browser only helps.
 */
export default function SubmitForm() {
  const [domain, setDomain] = useState<(typeof DOMAINS)[number]["id"]>("math");
  const [errors, setErrors] = useState<FieldError[]>([]);
  const [message, setMessage] = useState<string | null>(null);
  const [busy, setBusy] = useState(false);
  const d = DOMAINS.find((x) => x.id === domain)!;
  const errOf = (f: string) => errors.find((e) => e.field === f)?.message;

  async function submit(ev: FormEvent<HTMLFormElement>) {
    ev.preventDefault();
    if (busy) return;
    const f = new FormData(ev.currentTarget);
    const body = Object.fromEntries(["domain", "title", "statement", "why_open", "references", "area", "posed_by", "proposer", "email", "website"].map((k) => [k, String(f.get(k) ?? "")]));
    setBusy(true); setMessage(null); setErrors([]);
    try {
      const r = await fetch("/api/proposals", { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ ...body, license: f.get("license") === "on" }) });
      const j = (await r.json().catch(() => ({}))) as { ref?: string; key?: string; errors?: FieldError[]; message?: string };
      if (r.ok && j.ref && j.key) { window.location.assign(`/submit/${encodeURIComponent(j.ref)}?k=${encodeURIComponent(j.key)}`); return; }
      if (j.errors?.length) { setErrors(j.errors); setMessage("Please correct the fields marked below."); }
      else setMessage(j.message ?? "Something went wrong. Nothing was saved. Please try again.");
    } catch {
      setMessage("No connection. Nothing was saved. Please try again.");
    }
    setBusy(false);
  }

  const err = (f: string) => errOf(f) && <span className="pp-err" role="alert">{errOf(f)}</span>;
  return (
    <form className="pp-form" onSubmit={submit} noValidate>
      <div>
        <h1>Submit a problem</h1>
        <p className="pp-lead">Know an open problem that is not on Left to Solve yet? Send it here. A maintainer reads every proposal before anything is published.</p>
      </div>
      {message && <p className="callout" role="alert">{message}</p>}
      <fieldset className="pp-domains">
        <legend>Which field?</legend>
        {DOMAINS.map((x) => (
          <label key={x.id} className={`pp-domain ${x.id}`}>
            <input type="radio" name="domain" value={x.id} checked={domain === x.id} onChange={() => setDomain(x.id)} />
            <b>{x.label}</b><span>{x.sub}</span>
          </label>
        ))}
      </fieldset>
      <label className="pp-field">Title <small>Short and precise, as it would appear in the list.</small>
        <input className="input" name="title" required minLength={8} maxLength={200} placeholder={d.title} />{err("title")}</label>
      <label className="pp-field">The problem, stated precisely <small>{d.hint}</small>
        <textarea className="input" name="statement" rows={7} required minLength={40} maxLength={8000} />{err("statement")}</label>
      <label className="pp-field">Why it is still open <small>Where and when it was stated as open, and the latest known progress.</small>
        <textarea className="input" name="why_open" rows={4} required minLength={20} maxLength={4000} />{err("why_open")}</label>
      <label className="pp-field">References <small>At least one link, one per line: a paper, arXiv, a survey, a forum question.</small>
        <textarea className="input mono" name="references" rows={3} required placeholder="https://arxiv.org/abs/…" />{err("references")}</label>
      <div className="pp-two">
        <label className="pp-field">Area <small>Optional</small><input className="input" name="area" maxLength={80} placeholder={d.area} />{err("area")}</label>
        <label className="pp-field">Who first posed it <small>Optional</small><input className="input" name="posed_by" maxLength={200} />{err("posed_by")}</label>
        <label className="pp-field">Your name or handle <small>Shown publicly as the proposer if it is accepted.</small><input className="input" name="proposer" maxLength={80} autoComplete="nickname" />{err("proposer")}</label>
        <label className="pp-field">Email <small>Optional, never shown. Only to tell you the decision.</small><input className="input" type="email" name="email" maxLength={200} autoComplete="email" />{err("email")}</label>
      </div>
      <div className="pp-hp" aria-hidden="true"><label>Leave this empty <input name="website" tabIndex={-1} autoComplete="off" /></label></div>
      <label className="pp-check"><input type="checkbox" name="license" required />I agree that my text is published under CC BY-SA 4.0 if it is accepted.</label>
      {err("license")}
      <div className="pp-send">
        <button type="submit" className="btn-support" disabled={busy}>{busy ? "Sending…" : "Submit for review →"}</button>
      </div>
    </form>
  );
}
