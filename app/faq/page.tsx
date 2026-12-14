import Link from "@/components/Link";
import { REPO_URL } from "@/lib/site";

export const metadata = {
  title: "FAQ",
  description: "Left to Solve offers no equity, shares, tokens or revenue share. Points are a score. Prizes are offered and paid by others.",
};

export default function Faq() {
  return (
    <main className="wrap prose" style={{ maxWidth: 820 }}>
      <h1>Frequently asked questions</h1>

      <h2 id="equity">Do contributors get equity, shares, tokens or a cut of revenue?</h2>
      <p>
        <b>No.</b> Left to Solve does not offer equity, shares, stock options, tokens or revenue share to contributors.
        Solving a problem, reviewing a statement or contributing code gives you credit on the site, nothing else.
      </p>
      <p>
        Left to Solve has no token. The &quot;Left to Solve&quot; token community on X was not created by us, is not ours and is not endorsed by us.
      </p>

      <h2 id="points">What are points worth?</h2>
      <p>
        Nothing in money. Points are a score: they rank contributors and record who solved what. They cannot be bought, sold, cashed out or
        converted into anything. The site pays no one for solving a problem.
      </p>

      <h2 id="prizes">Who pays the prizes shown on some problems?</h2>
      <p>
        The people and institutions who posed those problems, never this site. The Clay Millennium Prizes are offered by the Clay Mathematics
        Institute; Erdős prizes are the ones Paul Erdős offered, recorded on erdosproblems.com. Left to Solve is not affiliated with them, takes
        no cut and has no say over who is awarded a prize. If you solve one, you claim it from them directly, under their rules.
        Anyone can work on these problems, here or anywhere else. See <Link href="/prizes">Prizes</Link>.
      </p>
      <p>
        Some third parties put their own bounties on problems listed here. Those bounties are theirs: Left to Solve does not hold or pay that money.
      </p>

      <h2 id="money">How is the site paid for?</h2>
      <p>
        By supporters and sponsors. Their money pays for the Lean checker&apos;s compute, the hosting, the database and the time spent reviewing
        statements and accepted proofs. Sponsors get their logo on the site. They get no say over what counts as a proof, and no share of
        anything contributors produce. See <Link href="/support">Support</Link> and <Link href="/sponsors">Sponsors</Link>.
      </p>
      <p>There is no ad network on the site. The only logos are those of the sponsors listed on the sponsors page.</p>

      <h2 id="ownership">Who owns the proofs and the statements?</h2>
      <p>
        Everything is public. The statements, the proofs and the site&apos;s code are in the <a href={REPO_URL}>public repository</a> under
        the Apache 2.0 licence, together with the history of who submitted what. Anyone can read, reuse or fork them. Credit for a proof goes
        to the GitHub account that submitted it.
      </p>

      <h2 id="contact">Something on the site says otherwise?</h2>
      <p>
        Tell us, and we will fix the wording: <a href={`${REPO_URL}/issues/new?title=FAQ`} target="_blank" rel="noreferrer">open an issue</a>.
      </p>
    </main>
  );
}
