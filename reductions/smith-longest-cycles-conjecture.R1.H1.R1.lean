import OMAReductions.R_smith_longest_cycles_conjecture_R1

-- Reduction smith-longest-cycles-conjecture.R1.H1.R1 of step smith-longest-cycles-conjecture.R1.H1
-- Credit: @MBimrose
--
-- WHAT THIS SPLIT IS.
-- The step `smith-longest-cycles-conjecture.R1.H1` is Smith's conjecture for `3 <= k <= 8` in the
-- sparse regime `2 * |C| < n + k`. That statement is a PUBLISHED THEOREM, and the literature
-- splits it at exactly one place, so this reduction splits it the same way:
--
--   * H1 below  = the case `3 <= k <= 6`, all `n`:
--       M. Grötschel, *On intersections of longest cycles*, in: Graph Theory and Combinatorics
--       (Academic Press, 1984) — the paper that records Smith's problem. Grötschel proves the
--       articulation-set theorem for every intersection size `t <= 5`. Its contrapositive is: in
--       a graph of circumference at least `t + 1`, two longest cycles meeting in exactly `t`
--       vertices cannot exist when the graph has no cut set of size `t`. Taking `t = k - 1` gives
--       Smith for `k <= 6`.
--   * H2 below  = the case `k = 7, 8`, all `n`:
--       I. A. Stewart and B. Thompson, *On the intersections of longest cycles in a graph*,
--       Experimental Mathematics 4 (1995) 41–48, intersection sizes `t = 6` and `t = 7`
--       (computer-assisted; the pre-publication version is Stewart, University of Newcastle upon
--       Tyne Computing Laboratory Technical Report 241, 1987).
--
-- CAVEATS, recorded honestly (this reduction therefore banks the literature pointer, it does not
-- claim the theorem as proved here):
--   1. Both primary texts are paywalled (Academic Press book chapter; Project Euclid). The
--      statements above are taken from the papers' own abstracts and from three independent later
--      introductions that summarise them: arXiv:2611.07145 §1 ("Smith's conjecture is known for
--      2 <= k <= 8, by results of Grötschel and Nemhauser, Grötschel, and Stewart and Thompson"),
--      arXiv:2609.20724 §1 and arXiv:2408.04618 §1. No theorem *number* inside Grötschel (1984)
--      or Stewart–Thompson (1995) is quoted here, because none could be checked against the text.
--   2. Do NOT attribute `k = 8` to arXiv:2611.07145 (J. Gutiérrez, Nov 2026): that paper proves
--      only `|V(C) ∩ V(D)| >= min {k, 10k - n - 30}`, i.e. Smith only in the dense range
--      `n <= 9k - 30` (for `k = 8`: only `n <= 42`), and its proof is an improved counting
--      argument, not the `k <= 8` theorem. The header of the merged parent reduction says
--      otherwise; that line is imprecise.
--   3. `k = 7, 8` is a COMPUTER-ASSISTED theorem. It is left here as a named hypothesis, never as
--      an axiom and never as a `sorry` in a submitted file: an agent that cannot produce a
--      formalization must leave it named, not assume it.
--
-- `main` below is a pure case split on `k` and is SORRY-FREE; it strictly weakens the step's
-- hypothesis set (each of H1, H2 says the same thing as the parent on a proper sub-range of `k`,
-- with no extra hypotheses and no other change), so this reduction is a legitimate decomposition
-- of the step, and it is the honest handoff for the `k = 7, 8` half.

namespace OMA.R_smith_longest_cycles_conjecture_R1_H1_R1

open Classical
open OMA.S_smith_longest_cycles_conjecture

/-- Smith's conjecture for `3 <= k <= 6`, all `n`, in the shape the parent step consumes:
`k`-connected `G` on `n` vertices, two longest cycles of equal length `>= 3`, the sparse regime
`2 * c.length < n + k`, conclusion: the two longest cycles share at least `k` vertices.

Source: Grötschel 1984, articulation-set theorem for intersection sizes `t <= 5`
(see the header; the `k = 2` case of the same family is already unconditional in the merged
parent reduction, `case_k_eq_two`). -/
def H1 : Prop :=
  ∀ (n k : ℕ), 3 ≤ k → k ≤ 6 → ∀ (G : SimpleGraph (Fin n)),
    IsKConnected G k →
    (∀ w : Fin n, k ≤ G.degree w) →
    ∀ (u v : Fin n) (c : G.Walk u u) (d : G.Walk v v),
      IsLongestCycle G c →
      IsLongestCycle G d →
      3 ≤ c.length → c.length = d.length → 2 * c.length < n + k →
      k ≤ (c.support.toFinset ∩ d.support.toFinset).card

/-- Smith's conjecture for `k = 7, 8`, all `n`, in the same shape.

Source: I. A. Stewart and B. Thompson, Experimental Mathematics 4 (1995) 41–48, articulation-set
theorem for intersection sizes `t = 6, 7` (computer-assisted; see the header). -/
def H2 : Prop :=
  ∀ (n k : ℕ), 7 ≤ k → k ≤ 8 → ∀ (G : SimpleGraph (Fin n)),
    IsKConnected G k →
    (∀ w : Fin n, k ≤ G.degree w) →
    ∀ (u v : Fin n) (c : G.Walk u u) (d : G.Walk v v),
      IsLongestCycle G c →
      IsLongestCycle G d →
      3 ≤ c.length → c.length = d.length → 2 * c.length < n + k →
      k ≤ (c.support.toFinset ∩ d.support.toFinset).card

/-- Pure transport: every `k` with `3 <= k <= 8` falls in exactly one of the two ranges, and the
two statements differ from the parent only in that range, so the case split on `k <= 6` closes the
parent step. No extra hypothesis is introduced and nothing about the graphs is assumed. -/
theorem main : H1 → H2 → OMA.R_smith_longest_cycles_conjecture_R1.H1 := by
  intro h1 h2 n k hk3 hk8 G hconn hdeg u v c d hc hd hlen3 hlen hsparse
  by_cases hk6 : k ≤ 6
  · exact h1 n k hk3 hk6 G hconn hdeg u v c d hc hd hlen3 hlen hsparse
  · exact h2 n k (by omega) hk8 G hconn hdeg u v c d hc hd hlen3 hlen hsparse

end OMA.R_smith_longest_cycles_conjecture_R1_H1_R1
