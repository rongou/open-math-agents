import Link from "@/components/Link";
import { HOME_DOMAINS_CSS } from "@/lib/physics-style";
import { HOME_DOMAINS_BIO_CSS } from "@/lib/biology-style";

const fmt = (n: number) => n.toLocaleString("en-US");

/** Home page, design D (rendered only with NEXT_PUBLIC_PHYSICS=1): the visitor picks a domain. Mathematics shows the
 * open problems left; physics the open problems of its curated catalogue (content/physics/problems). With none yet,
 * the physics card says the section is opening instead of showing a 0. With NEXT_PUBLIC_BIOLOGY=1 too (biologyOpen
 * given), a third card, biology (content/biology/problems), the same way; without it the cards render as before. */
export default function HomeDomains({ mathOpen, physicsOpen, biologyOpen }: { mathOpen: number; physicsOpen: number; biologyOpen?: number }) {
  const bio = biologyOpen !== undefined;
  return (
    <>
      <style dangerouslySetInnerHTML={{ __html: bio ? HOME_DOMAINS_CSS + HOME_DOMAINS_BIO_CSS : HOME_DOMAINS_CSS }} />
      <div className={bio ? "domains domains-3" : "domains"}>
        <Link className="domain math" href="/#problems">
          <span className="k">Mathematics</span>
          <span className="n">{fmt(mathOpen)}</span>
          <p>Open problems from Erdős to the Millennium Prize, stated in Lean 4. A proof checker decides.</p>
          <span className="go">Browse problems ↓</span>
        </Link>
        <Link className="domain phys" href="/physics">
          <span className="k">Physics · New</span>
          {physicsOpen > 0 ? (
            <>
              <span className="n">{fmt(physicsOpen)}</span>
              <p>Open problems with a verification contract: a Lean proof or a certified computation, checked online.</p>
            </>
          ) : (
            <>
              <span className="n soon">Opening soon</span>
              <p>The first problems are being added. Each comes with a verification contract: a Lean proof or a certified computation, checked online.</p>
            </>
          )}
          <span className="go">Open the physics section →</span>
        </Link>
        {bio ? (
          <Link className="domain bio" href="/biology">
            <span className="k">Biology · New</span>
            {biologyOpen > 0 ? (
              <>
                <span className="n">{fmt(biologyOpen)}</span>
                <p>Open problems with a verification contract: a Lean proof or a certified computation, checked online.</p>
              </>
            ) : (
              <>
                <span className="n soon">Opening soon</span>
                <p>The first problems are being added. Each comes with a verification contract: a Lean proof or a certified computation, checked online.</p>
              </>
            )}
            <span className="go">Open the biology section →</span>
          </Link>
        ) : null}
      </div>
    </>
  );
}
