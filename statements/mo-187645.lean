import Mathlib

namespace OMA.S_mo_187645

/-- Fibrewise integration on the cotangent bundle `T^* ℝ^n` transforms as a
scalar density of weight 1 on the base: under a base coordinate change with
invertible Jacobian matrix `M`, the induced cotangent fibre map `p ↦ (Mᵀ)⁻¹ p`
multiplies the fibrewise integral by `|det M|`. -/
theorem main :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → ℝ) → ℝ),
      M.det ≠ 0 →
      (∫ p : Fin n → ℝ, f (M.transpose⁻¹.mulVec p)) = |M.det| * (∫ p : Fin n → ℝ, f p) := by
  sorry

end OMA.S_mo_187645
