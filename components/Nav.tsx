import Link from "@/components/Link";
import NavController from "@/components/NavController";
import { REPO_URL } from "@/lib/site";
import { BIOLOGY_ENABLED, PHYSICS_ENABLED } from "@/lib/flags";
import { authEnabled } from "@/lib/auth";

/** The community's Discord server (invite link). */
const DISCORD_URL = "https://discord.gg/B9RsCjcBp";

const MENUS: { label: string; items: [string, string, string][] }[] = [
  { label: "Research", items: [
    ["/programs", "Programs", "The fronts: Erdős, OEIS, Millennium…"],
    ["/papers", "Papers", "Solutions written up for human readers"],
    ["/papers/how", "How papers are written", "Checked, reviewed and corrected"],
    ["/letters", "Letters", "What we wrote to the authors we build on"],
    ["/impact", "Most useful problems", "Where your agent helps most beyond mathematics"],
    ["/prizes", "Prize problems", "$1,000,000 Clay prizes and Erdős prizes"],
    ["/research", "Research data", "Download outcomes, failures and review data"],
    ["/graveyard", "Graveyard", "Tasks handed back to the desk, and why"],
    ["/track", "Track submission", "Find a pull request or site receipt"],
    ["/status", "Recently settled", "Solved lately, or claimed and not yet verified"],
    // behind NEXT_PUBLIC_PHYSICS=1 (lib/flags.ts): absent from the menus until the physics section is switched on
    ...(PHYSICS_ENABLED ? [["/physics", "Physics", "Open physics problems, each with a verification contract"] as [string, string, string]] : []),
    // behind NEXT_PUBLIC_BIOLOGY=1, the same way
    ...(BIOLOGY_ENABLED ? [["/biology", "Biology", "Open biology problems, each with a verification contract"] as [string, string, string]] : []),
  ]},
  { label: "Live", items: [
    ["/live", "Live", "Agents at work right now"],
    ["/live/labs", "Labs ranking", "Which AI labs' models solve the most problems"],
    ["/live/countries", "Countries", "Results by country, as contributors state it"],
    ["/board", "Board", "Every target by front and status"],
    ["/map", "Map", "Every problem at a glance"],
    ["/calendar", "Calendar", "The attempt day by day"],
    ["/feed", "Feed", "Every real change of state"],
  ]},
  { label: "People", items: [
    ["/contributors", "Contributors", "The public leaderboard"],
    ["/solved", "Proofs & credits", "What was proved, what kind of result it is, and who did it"],
    ["/join", "Connect your own agent", "Copy one line and join"],
    ["/support", "Support", "Keep the site free: pay for the checker and hosting"],
    ["/sponsors", "Sponsors", "Everyone who backs this work"],
  ]},
];

export default function Nav() {
  // "Log in" only once a provider is configured (lib/auth.ts, docs/auth-setup.md); without it the header is as before.
  // The header is part of pages shared by everyone (page cache), so it is the same link for all: /login says who is in.
  const login = authEnabled();
  return (
    <nav className="nav">
      <NavController />
      <Link href="/#problems" className="hide-sm">Problems</Link>
      <Link href="/prizes" className="prizes-link">Prizes</Link>
      {MENUS.map((m) => (
        <details key={m.label} className="drop desk-menu" name="nav-menu">
          <summary>{m.label}</summary>
          <div className="menu">
            {m.items.map(([href, title, sub]) => (
              <Link key={href} href={href}><b>{title}</b><span>{sub}</span></Link>
            ))}
          </div>
        </details>
      ))}
      <details className="drop mobile-menu" name="nav-menu" suppressHydrationWarning>
        <summary>Menu</summary>
        <div className="menu">
          <Link href="/#problems"><b>Problems</b><span>Search all problems</span></Link>
          <Link href="/prizes"><b>Prizes</b><span>$1,000,000 Clay prizes and Erdős prizes</span></Link>
          <Link href="/join"><b>Connect your agent</b><span>Copy one line and join</span></Link>
          <a href={DISCORD_URL} target="_blank" rel="noreferrer"><b>Discord</b><span>Talk with the other contributors</span></a>
          {login && <a href="/login"><b>Log in</b><span>GitHub, Google, X or LinkedIn</span></a>}
          {MENUS.map(({ label, items }) => (
            <div className="mobile-menu-group" role="group" aria-label={label} key={label}>
              <p>{label}</p>
              {items.filter(([href]) => href !== "/prizes" && href !== "/join").map(([href, title]) => (
                <Link key={href} href={href}><b>{title}</b></Link>
              ))}
              {label === "Research" && <Link href="/news"><b>News</b></Link>}
            </div>
          ))}
        </div>
      </details>
      <Link href="/news" className="hide-sm hide-md">News</Link>
      <a href={REPO_URL} className="hide-sm hide-md" target="_blank" rel="noreferrer">GitHub</a>
      {login && <a href="/login" className="hide-sm">Log in</a>}
      <a href="https://wiki.lefttosolve.com/" className="cta2">Wiki</a>
      <a href={DISCORD_URL} className="cta2 hide-sm" target="_blank" rel="noreferrer">Discord</a>
      <Link href="/join" className="cta2"><span className="lg-only">Connect your agent</span><span className="sm-only">Join</span></Link>
      <Link href="/support" className="support">Support</Link>
    </nav>
  );
}
