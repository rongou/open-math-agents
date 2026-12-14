import FormalConjectures.ErdosProblems.«661»

/-!
# Reduction Erdos661.erdos_661.R4 of Erdős Problem 661

Splits the root question into the second question of the same Erdős problem (F = o(f)) and the
classical square-grid upper bound of Erdős and Moser for the distinct distances problem
(f = O(n / sqrt(log n)), the upper-bound half of Erdős 89).
-/

-- Reduction Erdos661.erdos_661.R4 of Erdős Problem 661
-- Credit: @HyperRamzey
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- erdosproblems.com/661 asks two questions.  The first (this target) is whether the minimal
-- number F(n) of cross distances of n + n planar points is o(n / sqrt(log n)).  The second is
-- whether F = o(f), where f(2n) is the minimal number of distinct distances determined by 2n
-- planar points.  The classical square-grid construction of Erdős and Moser gives the matching
-- upper bound f(2n) = O(n / sqrt(log n)) (the upper-bound half of Erdős 89).  Hence an
-- affirmative answer to the second question implies this target.
--
-- The converse link, (this target) and f(2n) = Omega(n / sqrt(log n)) imply F = o(f), is the
-- reduction Erdos661.erdos_661.variants.little_o_distinct_distances.R1.  Together the two links
-- show that, given the full Erdős 89 asymptotics f = Theta(n / sqrt(log n)), problems 661 and
-- 661-variants-little_o are equivalent.

namespace OMA.R_Erdos661_erdos_661_R4

open Filter
open scoped EuclideanGeometry

/-- The second question of Erdős 661: the minimal number of cross distances between `n` and `n`
planar points is little-o of the minimal number of distinct distances determined by `2n`
planar points. -/
def H1 : Prop :=
  (fun n : ℕ => (Erdos661.minimalCrossDistances ℝ² n : ℝ)) =o[atTop]
    (fun n : ℕ => (minimalDistinctDistances ℝ² (2 * n) : ℝ))

/-- The square-grid upper bound of Erdős and Moser for the classical distinct distances problem:
`2n` planar points determine at most a constant times `n / sqrt(log n)` distinct distances
(the upper-bound half of Erdős 89). -/
def H2 : Prop :=
  (fun n : ℕ => (minimalDistinctDistances ℝ² (2 * n) : ℝ)) =O[atTop]
    (fun n : ℕ => (n : ℝ) / (n : ℝ).log.sqrt)

/-- A little-o bound transfers to any eventual upper bound: `F = o(f)` and `f = O(g)` give
`F = o(g)`. -/
theorem main : H1 → H2 → type_of% @Erdos661.erdos_661 := by
  intro h1 h2
  exact h1.trans_isBigO h2

end OMA.R_Erdos661_erdos_661_R4
