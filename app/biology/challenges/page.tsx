import Link from "@/components/Link";
import { biologyChallenges, biologyChallengeCounts, contractCount } from "@/lib/biology-challenges";
import { diseaseCards } from "@/lib/biology-plain";
import { jsonLd, breadcrumbList } from "@/lib/seocore";
import { SITE } from "@/lib/site";

export const metadata = {
  title: "Grand challenges (biology)",
  description: "Big goals of biology and medicine, stated honestly, each with the precise, machine-checkable open problems that feed into it.",
  alternates: { canonical: "/biology/challenges" },
};

const fmt = (n: number) => n.toLocaleString("en-US");
const plural = (n: number, one: string, many = `${one}s`) => `${fmt(n)} ${n === 1 ? one : many}`;

/** The grand challenges hub, laid out as the biology listing (app/biology/page.tsx): hero, then one row per challenge
 * with the same classes as the problem rows. No new style: the biology layout's classes only. */
export default function BiologyChallenges() {
  const challenges = biologyChallenges();
  const byId = new Map(challenges.map((c) => [c.id, c]));
  // the disease's name and plain goal when the file has them (lib/biology-plain.ts), in the cards' order
  const cards = diseaseCards(challenges);
  const linked = new Set(challenges.flatMap((c) => c.problems)).size;
  const ld = jsonLd({
    "@context": "https://schema.org",
    "@graph": [breadcrumbList([{ name: "Left to Solve", url: SITE }, { name: "Biology", url: `${SITE}/biology` }, { name: "Grand challenges" }])],
  });

  return (
    <main>
      <script type="application/ld+json" dangerouslySetInnerHTML={{ __html: ld }} />
      <section className="hero wrap">
        <div className="crumbs" style={{ paddingTop: 0, marginBottom: 14 }}><Link href="/biology">Biology</Link> / Grand challenges</div>
        <span className="eyebrow">Biology · grand challenges</span>
        <h1>Big goals, <em>precise problems</em>.</h1>
        <p className="lead lead-sm">
          Curing a disease is not a theorem. But behind each of these goals sit mathematical questions that are open, precise, and
          checkable by a machine: a Lean proof or a certified computation. Each page says what the goal is, why mathematics or
          computation is a bottleneck there, and, plainly, what solving the listed problems would and would not achieve.
        </p>
      </section>

      <section className="block wrap" id="challenges">
        <div className="h2">
          <h2>The challenges</h2>
        </div>
        <div className="results">
          {cards.map((d) => {
            const c = byId.get(d.id)!;
            const n = biologyChallengeCounts(c);
            return (
              <Link key={c.id} className="row chal-row" href={`/biology/challenges/${encodeURIComponent(c.id)}`}>
                <div>
                  <h3>{d.disease}</h3>
                  <p>{d.headline}</p>
                  <div className="meta">
                    {n.lean > 0 && <span className="badge">{contractCount(n.lean, "lean")}</span>}
                    {n.certified > 0 && <span className="badge">{contractCount(n.certified, "certified")}</span>}
                    {n.candidates > 0 && <span className="badge known">{fmt(n.candidates)} in review</span>}
                  </div>
                </div>
                <div className="side">
                  <span className="badge open">{plural(n.problems, "problem")}</span>
                </div>
              </Link>
            );
          })}
          {challenges.length === 0 && (
            <div className="row"><div><h3>No challenge yet.</h3><p>The maintainers are writing them. Meanwhile, the <Link href="/biology">biology problems</Link> are open.</p></div></div>
          )}
        </div>
        <p style={{ color: "var(--muted)", fontSize: ".85rem", margin: "12px 0 0" }}>
          {plural(challenges.length, "challenge")}, linking {plural(linked, "problem")} of the <Link href="/biology">biology catalogue</Link>. A problem can feed several challenges. &ldquo;In review&rdquo; marks ideas not yet in the catalogue: they become problems only once the
          maintainers have written them with a verification contract.
        </p>
      </section>
    </main>
  );
}
