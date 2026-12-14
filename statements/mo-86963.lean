import Mathlib

namespace OMA.S_mo_86963

/-- The base of the conifold `z₁ z₄ - z₂ z₃ = 0` in `ℂ⁴ ≅ M₂(ℂ)` (matrices of determinant `0`
and Frobenius norm `1`) is a single orbit of the action `(U, V) ↦ U * M * Vᴴ` of
`SU(2) × SU(2)` through the rank-one matrix `E₁₁`. -/
theorem main :
    ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      (M.det = 0 ∧
        Complex.normSq (M 0 0) + Complex.normSq (M 0 1) +
        Complex.normSq (M 1 0) + Complex.normSq (M 1 1) = 1) ↔
      ∃ U V : Matrix.specialUnitaryGroup (Fin 2) ℂ,
        M = U.1 * Matrix.of ![![1, 0], ![0, 0]] * V.1.conjTranspose := by
  sorry

end OMA.S_mo_86963
