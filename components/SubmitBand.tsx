/** Home page, option B (owner's choice, 11 Dec 2026): a blue band right under the domain cards that sends visitors to
 * /submit. Rendered only with NEXT_PUBLIC_SUBMIT=1 (lib/flags.ts SUBMIT_ENABLED); the header is unchanged. A plain <a>:
 * /submit is skipped by the page cache (worker/entry.ts), so a client-side navigation would gain nothing. */
export default function SubmitBand() {
  return (
    <div className="submit-band">
      <div>
        <h2>Know an open problem we are missing?</h2>
        <p>Mathematics, physics or biology. Send it in two minutes. Every proposal is read by a maintainer before it goes on the site, and it is credited to you.</p>
        <a href="/proposed" className="submit-band-more">See the problems already accepted →</a>
      </div>
      <a href="/submit" className="submit-band-btn">Submit a problem<span aria-hidden="true"> →</span></a>
    </div>
  );
}
