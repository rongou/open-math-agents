import Mathlib

/-! Xu and Zhao, *Alternating Multiple T-Values: Weighted Sums, Duality, and
Dimension Conjecture* (arXiv:2009.10774), equations (1.3) and Conjecture 1.2.5. -/

namespace OMA.S_arxiv_2009_10774

/-- Finite truncation of equation (1.3), with upper index at most N.
The tuple m encodes the strictly increasing positive indices as m i + 1. -/
noncomputable def partialT {r : ℕ} (k : Fin r → ℕ) (σ : Fin r → ℝ) (N : ℕ) : ℝ := by
  classical
  exact 2 ^ r * ∑ m : Fin r → Fin N, if StrictMono m then
    ∏ i, σ i ^ ((m i).val + 1) /
      (2 * ((m i).val + 1 : ℝ) - (i.val + 1 : ℝ)) ^ k i
    else 0

/-- The weight-w space spanned by the admissible real T-values. Taking limits
of the strictly ordered truncations preserves conditionally convergent cases. -/
noncomputable def weightSpace (w : ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ {t : ℝ | ∃ (r : ℕ) (k : Fin (r + 1) → ℕ) (σ : Fin (r + 1) → ℝ),
    (∀ i, 0 < k i) ∧ (∑ i, k i) = w ∧ (∀ i, σ i = 1 ∨ σ i = -1) ∧
    (k (Fin.last r), σ (Fin.last r)) ≠ (1, 1) ∧
    Filter.Tendsto (partialT k σ) Filter.atTop (nhds t)}

/-- Coefficients of the reciprocal of 1 - t - t² - t³. -/
def expectedDimension : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | n + 3 => expectedDimension (n + 2) + expectedDimension (n + 1) + expectedDimension n

theorem main : ∀ w : ℕ, 1 ≤ w →
    Module.finrank ℚ (weightSpace w) = expectedDimension w := by
  sorry

end OMA.S_arxiv_2009_10774
