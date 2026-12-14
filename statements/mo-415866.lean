import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# MathOverflow 415866: Direct Proof that Badly Approximable Numbers Have Full Hausdorff Dimension

A real number $x \in \mathbb{R}$ is *badly approximable* if there exists $c > 0$ such that
for all integers $p \in \mathbb{Z}$ and positive integers $q \in \mathbb{N}^+$,
$$\left|x - \frac{p}{q}\right| > \frac{c}{q^2}.$$
We formalize Jarník's theorem (1928): the set of badly approximable numbers has full
Hausdorff dimension $1$ in $\mathbb{R}$ (proved directly via $R$-adic Cantor subsets without
Schmidt games).
-/

namespace OMA.S_mo_415866

theorem main :
    dimH {x : ℝ | ∃ c : ℝ, 0 < c ∧
      ∀ (p : ℤ) (q : ℕ), 0 < q → c / (q : ℝ) ^ 2 < |x - (p : ℝ) / (q : ℝ)|} = 1 := by
  sorry

end OMA.S_mo_415866
