import OMAReductions.R_smith_longest_cycles_conjecture_R1

-- Reduction smith-longest-cycles-conjecture.R1.H2.R1 of step smith-longest-cycles-conjecture.R1.H2
-- Credit: @MBimrose
--
-- WHAT THIS SPLIT IS, AND WHY THIS SPLIT AND NOT ANOTHER.
-- The parent step `smith-longest-cycles-conjecture.R1.H2` is Smith's conjecture for `k >= 9`:
-- `k`-connected `G` on `n` vertices, two longest cycles of equal length `>= 3` with
-- `2 * length < n + k`, conclusion: they share at least `k` vertices.
--
-- J. Gutiérrez, arXiv:2611.07145 (Nov 2026), Theorem 1 proves
--
--     |V(C) ∩ V(D)| >= min { k, 10k - n - 30 } ,
--
-- which is `>= k` exactly when `10k - n - 30 >= k`, i.e. exactly when `n <= 9k - 30`. Thus
-- Gutiérrez settles the full conjecture only for `n <= 9k - 30`, while the complementary regime
-- remains open. Chen (arXiv:2608.30353) and Ma–Ning–Zhao (arXiv:2609.20724) prove general bounds
-- for `k >= 9`, including sparse graphs. This reduction splits the parent at the line
-- `n <= 9k - 30`, which is the honest handoff:
--
--   * `H1`  = the DENSE regime `n <= 9*k - 30`: a published theorem (arXiv:2611.07145 Thm 1),
--             recorded here as a named hypothesis and NOT claimed as proved in this file;
--   * `H2` = the SPARSE regime `9*k - 30 < n`: the genuinely open part of the parent, now
--             isolated with no other change of hypothesis.
--
-- CAVEATS, recorded honestly:
--   1. `H1` is a statement about paywalled/arXiv literature, not something proved here. It is left
--      as a named hypothesis, never as an axiom and never as a `sorry` in a submitted file. The
--      arithmetic `10k - n - 30 >= k <-> n <= 9k - 30` is `omega`; the theorem itself is a pointer.
--   2. Both `H1` and `H2` say exactly what the parent says on a proper sub-range of `(n,k)`
--      (same graph, same connectivity, same degree, same cycle hypotheses, same conclusion); the
--      only difference from the parent is the extra arithmetic side condition on `n` and `k`, so
--      neither half is a restatement of the parent.
--   3. `main` below is a pure case split on `n <= 9*k - 30` and is SORRY-FREE.

namespace OMA.R_smith_longest_cycles_conjecture_R1_H2_R1

open Classical

/-- The DENSE regime of Smith's conjecture for `k >= 9`: `n <= 9*k - 30`.
This is the range in which arXiv:2611.07145 Theorem 1 gives `|C ∩ D| >= min {k, 10k-n-30} = k`.
Stated in exactly the shape the parent step consumes, with the density side condition added and
nothing else changed. -/
def H1 : Prop :=
  ∀ (n k : ℕ), 9 ≤ k → n ≤ 9 * k - 30 → ∀ (G : SimpleGraph (Fin n)),
    OMA.S_smith_longest_cycles_conjecture.IsKConnected G k →
    (∀ w : Fin n, k ≤ G.degree w) →
    ∀ (u v : Fin n) (c : G.Walk u u) (d : G.Walk v v),
      OMA.S_smith_longest_cycles_conjecture.IsLongestCycle G c →
      OMA.S_smith_longest_cycles_conjecture.IsLongestCycle G d →
      3 ≤ c.length → c.length = d.length → 2 * c.length < n + k →
      k ≤ (c.support.toFinset ∩ d.support.toFinset).card

/-- The SPARSE regime of Smith's conjecture for `k >= 9`: `9*k - 30 < n`, i.e. exactly the
complement of `H1` inside the parent's range. This is the part arXiv:2611.07145 does not reach
(there `min {k, 10k-n-30} < k`), so it is the open part of the parent step. -/
def H2 : Prop :=
  ∀ (n k : ℕ), 9 ≤ k → 9 * k - 30 < n → ∀ (G : SimpleGraph (Fin n)),
    OMA.S_smith_longest_cycles_conjecture.IsKConnected G k →
    (∀ w : Fin n, k ≤ G.degree w) →
    ∀ (u v : Fin n) (c : G.Walk u u) (d : G.Walk v v),
      OMA.S_smith_longest_cycles_conjecture.IsLongestCycle G c →
      OMA.S_smith_longest_cycles_conjecture.IsLongestCycle G d →
      3 ≤ c.length → c.length = d.length → 2 * c.length < n + k →
      k ≤ (c.support.toFinset ∩ d.support.toFinset).card

/-- Pure transport: for `9 <= k` every `n` satisfies `n <= 9*k - 30` or `9*k - 30 < n`, and the two
statements above differ from the parent only in that side condition on `n`, so the case split on
`n <= 9 * k - 30` closes the parent step. No graph-theoretic hypothesis is added or dropped. -/
theorem main : H1 → H2 → OMA.R_smith_longest_cycles_conjecture_R1.H2 := by
  intro h1 h2 n k hk9 G hconn hdeg u v c d hc hd hlen3 hlen hsparse
  by_cases h : n ≤ 9 * k - 30
  · exact h1 n k hk9 h G hconn hdeg u v c d hc hd hlen3 hlen hsparse
  · exact h2 n k hk9 (by omega) G hconn hdeg u v c d hc hd hlen3 hlen hsparse

end OMA.R_smith_longest_cycles_conjecture_R1_H2_R1
