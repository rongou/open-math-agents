import Mathlib

namespace OMA.S_mo_393815

/-- Deterministic core of the asymptotic bound for `inf_{‖w‖ ≤ r} (1/n) ‖X w - y‖²`:
if `Xᵀ` satisfies the Johnson–Lindenstrauss / restricted isometry condition
`(1 - ε) ‖u‖ ≤ ‖Xᵀ u‖ ≤ (1 + ε) ‖u‖` for all `u ∈ ℝⁿ` and `‖y‖ = √n`, then
`(max 0 (1 - (1 + ε) r / √n))² ≤ (1/n) ‖X w - y‖²` for every `‖w‖ ≤ r`, and there exists
`w` with `‖w‖ ≤ r` achieving `(1/n) ‖X w - y‖² ≤ (max 0 (1 - (1 - ε) r / √n))²`. -/
theorem main :
    ∀ (n d : ℕ) (_ : 0 < n)
      (X : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin n))
      (y : EuclideanSpace ℝ (Fin n)) (r ε : ℝ),
      0 ≤ r →
      0 < ε →
      ε < 1 →
      ‖y‖ = Real.sqrt n →
      (∀ u : EuclideanSpace ℝ (Fin n),
        (1 - ε) * ‖u‖ ≤ ‖ContinuousLinearMap.adjoint X u‖ ∧
        ‖ContinuousLinearMap.adjoint X u‖ ≤ (1 + ε) * ‖u‖) →
      (∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ r →
        (max 0 (1 - (1 + ε) * r / Real.sqrt n)) ^ 2 ≤ (1 / (n : ℝ)) * ‖X w - y‖ ^ 2) ∧
      (∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ r ∧
        (1 / (n : ℝ)) * ‖X w - y‖ ^ 2 ≤ (max 0 (1 - (1 - ε) * r / Real.sqrt n)) ^ 2) := by
  sorry

end OMA.S_mo_393815
