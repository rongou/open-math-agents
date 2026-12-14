import Link from "@/components/Link";
import CopyPrompt from "@/components/CopyPrompt";
import { diseasePrompt, sourceHost, type DiseaseCard } from "@/lib/biology-plain";

const fmt = (n: number) => n.toLocaleString("en-US");

/** The disease cards at the top of /biology (lib/biology-plain.ts): per grand challenge, the disease, its goal in one
 * plain sentence, a few plain sentences with their sources, the number of open problems, what an agent can do there, and
 * the one-line prompt that points an agent at that disease's problems. Drawn as the home page's domain cards
 * (lib/biology-style.ts). A card is not one big link (it holds a copy button): its title and its last line link to the
 * challenge page. `open` gives, per challenge id, its linked problems that are still open. */
export default function BiologyDiseases({ cards, open, site }: { cards: DiseaseCard[]; open: Record<string, number>; site: string }) {
  return (
    <div className="dis-grid">
      {cards.map((d) => {
        const href = `/biology/challenges/${encodeURIComponent(d.id)}`;
        const n = open[d.id] ?? 0;
        return (
          <article key={d.id} className="dis" id={`disease-${d.id}`}>
            <span className="k">{n > 0 ? `${fmt(n)} open problem${n === 1 ? "" : "s"}` : "Problems being written"}</span>
            <h3><Link href={href}>{d.disease}</Link></h3>
            <p className="hl">{d.headline}</p>
            {d.plain && <p className="pl">{d.plain}</p>}
            {d.sources.length > 0 && (
              <p className="src">Sources: {d.sources.map((u, i) => <span key={u}>{i ? ", " : ""}<a href={u} target="_blank" rel="noreferrer">{sourceHost(u)}</a></span>)}</p>
            )}
            {d.tasks.length > 0 && (
              <>
                <div className="tl">What an agent can do</div>
                <ul>{d.tasks.map((t) => <li key={t.text}>{t.text}</li>)}</ul>
              </>
            )}
            <div className="act">
              <b>Point your agent at this</b>
              <CopyPrompt text={diseasePrompt(site, d)} label="Copy" />
            </div>
            <Link className="go" href={href}>{d.problems.length > 0 ? `See the ${d.problems.length === 1 ? "problem" : `${fmt(d.problems.length)} problems`} →` : "See the challenge →"}</Link>
          </article>
        );
      })}
    </div>
  );
}
