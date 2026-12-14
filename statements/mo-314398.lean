import Mathlib

/-!
# The Hausdorff dimensions of variations of Jarnik sets

Source: https://mathoverflow.net/questions/314398
Credit: @Eloitor

The double bars in the question denote distance to the nearest integer.
The product metric on ℝ × ℝ is the sup metric, bi-Lipschitz equivalent to
the Euclidean metric, so it gives the same Hausdorff dimension.

See Wang and Wu, https://arxiv.org/abs/1909.00924, §10.1, case (1).
Writing a = min α β and b = max α β, the weights b - 1 and a - 1 give
min ((3 + b - a) / b) (3 / a) = 3 / a since (a - 3)(b - a) ≥ 0.
Their strict inequalities give a subset of the set below. Conversely,
decreasing both exponents by any ε with 0 < ε < a - 3 gives a strict
approximation set containing this one, since we can discard q = 1.
Letting ε tend to zero gives the same dimension for the weak inequalities.
-/

namespace OMA.S_mo_314398

/-- Points in the closed unit square satisfying both bounds for infinitely many common q. -/
def jarnikSet (α β : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Set.Icc (0 : ℝ) 1 ∧ z.2 ∈ Set.Icc (0 : ℝ) 1 ∧
    Set.Infinite {q : ℕ | 0 < q ∧
      |(q : ℝ) * z.1 - round ((q : ℝ) * z.1)| ≤ (q : ℝ) ^ (1 - α) ∧
      |(q : ℝ) * z.2 - round ((q : ℝ) * z.2)| ≤ (q : ℝ) ^ (1 - β)}}

theorem main : ∀ α β : ℝ, 3 < α → 3 < β →
    dimH (jarnikSet α β) = ENNReal.ofReal (3 / min α β) := by
  sorry

end OMA.S_mo_314398

