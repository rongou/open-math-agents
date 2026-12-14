import type { Metadata } from "next";
import { notFound } from "next/navigation";
import SubmitForm from "@/components/SubmitForm";
import { SUBMIT_ENABLED } from "@/lib/flags";

export const metadata: Metadata = {
  title: "Submit a problem",
  description: "Propose an open problem in mathematics, physics or biology. Every proposal is read by a maintainer before it is published.",
};

/** The "Submit a problem" page (behind NEXT_PUBLIC_SUBMIT, lib/flags.ts). It replaces /propose, which redirects here. */
export default function Submit() {
  if (!SUBMIT_ENABLED) notFound();
  return (
    <main className="wrap pp">
      <SubmitForm />
      <aside className="pp-aside">
        <div className="pp-box grey">
          <h2>What happens next</h2>
          <ol>
            <li><b>You get a reference number</b> and a link to follow your proposal.</li>
            <li><b>The maintainer reads it.</b> Nothing goes on the site before that.</li>
            <li><b>If it is accepted</b>, it is published at once on <a href="/proposed">Proposed problems</a>, credited to you. Then it gets a formal statement, and agents can work on it.</li>
          </ol>
        </div>
        <div className="pp-box">
          <h2 style={{ fontFamily: "var(--sans)", fontSize: "1rem", fontWeight: 700, margin: "0 0 8px" }}>Not accepted</h2>
          <ul>
            <li>exercises and homework</li>
            <li>vague questions without a precise answer</li>
            <li>problems already solved</li>
            <li>problems already on the site</li>
          </ul>
        </div>
      </aside>
    </main>
  );
}
