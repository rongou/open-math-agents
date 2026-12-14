import Mathlib

namespace OMA.S_mo_282821

/-- In dimension `n = 1` on `(ℝ, g_Euc)`, the Lie derivative of the Euclidean metric
along a vector field `Z` is `L_Z g = 2 Z'`. For any `τ ≥ 1 / 2`, `R > 0`, and
`Z ∈ C¹(ℝ)` vanishing at `±R`, the weighted Poincaré–Hardy inequality
`∫_{-R}^R Z(x)^2 |x|^{2τ - 1} dx ≤ (1 / (4τ^2)) ∫_{-R}^R (2 Z'(x))^2 |x|^{2τ + 1} dx`
holds. -/
theorem main :
    ∀ (τ R : ℝ), (1 / 2 : ℝ) ≤ τ → 0 < R →
    ∀ (Z : ℝ → ℝ), ContDiff ℝ 1 Z → Z R = 0 → Z (-R) = 0 →
      (∫ x in (-R)..R, (Z x) ^ 2 * |x| ^ (2 * τ - 1)) ≤
        (1 / (4 * τ ^ 2)) * (∫ x in (-R)..R, (2 * deriv Z x) ^ 2 * |x| ^ (2 * τ + 1)) := by
  sorry

end OMA.S_mo_282821
