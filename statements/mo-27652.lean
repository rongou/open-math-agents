import Mathlib

namespace OMA.S_mo_27652

/-- Decomposition of the variety of 1-dimensional subalgebras of `M₂(ℂ)` into its two
    irreducible components: scalar matrices and singular matrices (`det A = 0`).
    A matrix `A ∈ M₂(ℂ)` spans a (at most) 1-dimensional subalgebra (`∃ c, A^2 = c • A`)
    if and only if either `A` is a scalar multiple of the identity or `A.det = 0`. -/
theorem main : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ),
    (∃ c : ℂ, A ^ 2 = c • A) ↔ (∃ c : ℂ, A = c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∨ A.det = 0 := by
  sorry

end OMA.S_mo_27652
