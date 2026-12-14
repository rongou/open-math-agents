/** The third home page card, biology (components/HomeDomains.tsx), shipped only while the biology section is on
 * (NEXT_PUBLIC_BIOLOGY=1) and added after HOME_DOMAINS_CSS (lib/physics-style.ts), never to app/globals.css: with the flag
 * off the home page stays exactly as it was. No new colour: the biology card uses the site's blue --accent (the
 * mathematics colour) without the mathematics card's highlighted border. Three cards side by side on a desktop, one
 * above the other from 720px down, as the two cards before. */
export const HOME_DOMAINS_BIO_CSS = `
.domains.domains-3{grid-template-columns:repeat(3,minmax(0,1fr))}
.domain.bio:hover{border-color:var(--accent);background:var(--accent-tint)}
@media (max-width:720px){.domains.domains-3{grid-template-columns:minmax(0,1fr)}}`;

/** The biology pages' own few rules (app/biology/layout.tsx, after the physics section's), for the plain-language layer
 * (lib/biology-plain.ts): the disease cards at the top of /biology, drawn as the home page's domain cards (same border,
 * radius, padding, serif number and blue --accent label), and the plain sentence of a problem row, with the formal
 * excerpt under it in smaller, fainter type. Light theme only, no new colour. Three cards a row on a desktop, two on a
 * tablet, one on a phone. On a phone, a paragraph of a problem's statement or "Why it is open" whose inline formula is
 * wider than the screen scrolls sideways instead of being cut off (html, body clip the overflow); the 4px padding under it
 * (room for the scrollbar and deep formulas) is given back by the bottom margin, so the spacing barely moves. */
export const BIOLOGY_SECTION_CSS = `
.hero.hero-bio{padding-top:44px;padding-bottom:0}
.hero.hero-bio h1{font-size:clamp(2rem,4.2vw,3.2rem);max-width:24ch;margin:16px 0 12px}
.hero.hero-bio p.lead{margin-bottom:0}
.h2.dis-h2{flex-wrap:wrap;row-gap:4px}
.h2.dis-h2 h2{flex:none}
.bio-any{margin:0 0 22px}
.bio-any .prompt-note{margin-bottom:0}
.dis-grid{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:16px}
.dis{display:flex;flex-direction:column;align-items:stretch;min-width:0;border:1px solid var(--line-2);border-radius:var(--radius);padding:20px 22px;background:var(--bg)}
.dis:hover{border-color:var(--accent)}
.dis .k{font-size:.78rem;font-weight:700;letter-spacing:.06em;text-transform:uppercase;color:var(--accent)}
.dis h3{font-family:var(--serif);font-weight:500;font-size:1.75rem;line-height:1.1;letter-spacing:-.01em;margin:6px 0 8px}
.dis h3 a{text-decoration:none}
.dis h3 a:hover{color:var(--accent)}
.dis .hl{margin:0 0 8px;font-weight:600;line-height:1.4}
.dis .pl{margin:0 0 6px;color:var(--muted);font-size:.92rem;line-height:1.5}
.dis .src{margin:0 0 10px;color:var(--faint);font-size:.78rem;overflow-wrap:anywhere}
.dis .src a{color:var(--faint)}
.dis .tl{margin:6px 0 4px;font-size:.78rem;text-transform:uppercase;letter-spacing:.06em;color:var(--muted);font-weight:600}
.dis ul{margin:0 0 12px;padding-left:1.15em;font-size:.88rem;line-height:1.45;color:var(--text)}
.dis ul li+li{margin-top:4px}
.dis .act{margin-top:auto;padding-top:10px}
.dis .act b{display:block;font-size:.85rem;font-weight:600;margin:0 0 6px}
.dis .prompt{flex-direction:column;max-width:none}
.dis .prompt code{white-space:normal;overflow-wrap:anywhere;font-size:.78rem;line-height:1.45;padding:10px 12px}
.dis .prompt button{padding:9px 12px}
.dis .go{display:inline-block;padding-top:12px;font-weight:600;font-size:.92rem;color:var(--accent);text-decoration:none}
.dis .go:hover{text-decoration:underline}
.row p.bio-plain{color:var(--text)}
.row p.bio-formal{margin-top:4px;font-size:.8rem;color:var(--faint);-webkit-line-clamp:1}
.chal-lead{font-size:1.15rem;line-height:1.45;margin:14px 0 8px;max-width:62ch;font-weight:600}
.chal-plain{color:var(--muted);max-width:68ch;margin:0 0 8px;line-height:1.55}
.chal-src{color:var(--faint);font-size:.85rem;margin:0 0 14px;overflow-wrap:anywhere}
.chal-src a{color:var(--faint)}
.chal-tasks{margin:0;padding-left:1.2em;line-height:1.5}
.chal-tasks li+li{margin-top:8px}
.chal-tasks .ids{display:flex;gap:6px;flex-wrap:wrap;margin-top:4px}
.chal-tasks .ids .badge{white-space:normal;text-align:left}
.plain-st{font-size:1.05rem;line-height:1.5;margin:0 0 12px}
@media (max-width:720px){.pgrid .statement>p,.pgrid #why>div>p{overflow-x:auto;overflow-y:hidden;padding-bottom:4px}.pgrid .statement>p{margin-bottom:calc(.8em - 4px)}.pgrid #why>div>p{margin-bottom:calc(1em - 4px)}}
@media (max-width:1000px){.dis-grid{grid-template-columns:repeat(2,minmax(0,1fr))}}
@media (max-width:640px){.dis-grid{grid-template-columns:minmax(0,1fr);gap:12px}.dis{padding:16px 18px}.dis h3{font-size:1.5rem}}`;
