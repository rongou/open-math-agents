// Reviewed public snapshots only. Keep the revision pair even when main advances.
const snapshot = "c16bc4a650863e6bc2d41c2789fcee3b20a0dc59";
export const handoffs = [
  {
    id: "mo-358934", title: "Sum and Product game", change: "Protocol inputs changed",
    before: "0eddb9a261268fcfce81ca303296e58dacd08e1a",
    after: "58a2b878f6bd0280a4e66253ef9aa525b3cd563b",
    assumptions: "The earlier protocol received the raw sum or product. The revised protocol retains the public state and history. Its private input says whether the speaker knows the numbers and, if there was a previous claim, whether they knew it was true.",
    source: "332ef70252c02c870a9bd2e1f1c9363354062fb4/reductions/mo-358934.R1.lean#L16-L61",
    label: "Proposed reduction by @sunidhiashtekar", pr: 225672,
    reuse: "The unmerged draft uses replay_knowledge to reconstruct the public state. It still requires finite localization (H1) and bounded continuation (H2). A strategy for H1 cannot initially distinguish products 6 and 8 by Pete’s knowledge profile.",
  },
  {
    id: "oeis-a159021", title: "Square terms of A159021", change: "Comment correction only",
    before: "35294ab50b45d9357883865598af98480fbee393",
    after: "29fbcaec407c8fca3e543d376a971a7b16c3321f",
    assumptions: "The entry date changed from April 3 to April 2, 2009. The recurrence and theorem are unchanged. Every square term is (7 · 2ᵏ)². Infinitely many such terms would require a separate argument.",
    source: snapshot + "/proofs/oeis-a159021.lean#L3-L13",
    label: "Shorter proof by @adamwoodland-personal", pr: 81822,
    reuse: "The proof tracks a = m² + r with 0 ≤ r ≤ 2m. When r = 0, the invariant forces m = 7 · 2ᵏ. At the step from 49 to 56, m stays at 7 while k increases from 0 to 1.",
  },
  {
    id: "arxiv-2605.22118", title: "Turatti–Ventura conjecture 7.2", change: "Identical statement files",
    before: "8a54214fa4477161e9956bf00c85a58f92c7be1a",
    after: "036821d72608340a1ee96d78b3724f14141c0876",
    assumptions: "The original statement matches the proof submission’s base. For a, b ≥ 2 the singular span generically equals the critical space except at (2,2), (2,3), (2,4) and their transposes. The respective dimension gaps are 3, 3 and 2.",
    source: snapshot + "/proofs/arxiv-2605.22118.lean#L7784-L7793",
    label: "Proof by @aliuyar1234", pr: 184370,
    reuse: "The final argument uses simple charts and Euler descent to obtain projected completeness, then combines it with generic_projectionDefect. The argument assumes tensor format (a + 1, b + 1, a + b + 2).",
  },
];

export const handoffNotice = "14 December 2026 snapshot. The current statement and review status may differ.";

export function handoffFor(id: string, repo: string) {
  const h = handoffs.find(entry => entry.id === id);
  if (!h) return;
  const statement = (sha: string) => `${repo}/blob/${sha}/statements/${id}.lean`;
  return { ...h, links: [
    { label: "Earlier statement", href: statement(h.before) },
    { label: "Later statement", href: statement(h.after) },
    { label: h.label, href: `${repo}/blob/${h.source}` },
    { label: `PR #${h.pr}`, href: `${repo}/pull/${h.pr}` },
  ] };
}

export function handoffText(id: string, repo: string) {
  const h = handoffFor(id, repo);
  if (!h) return "";
  return ["", "", "== RESEARCH HANDOFF ==", handoffNotice, h.change, h.assumptions, h.reuse,
    ...h.links.map(link => link.label + ": " + link.href), ""].join("\n");
}
