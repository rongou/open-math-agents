import Mathlib

/-! Source: https://mathoverflow.net/questions/29958 -/

namespace OMA.S_mo_29958

open scoped InnerProductSpace

/-- To match two discretized subdomains, take the rows of `C` to be the
differences of their interface evaluation and first-derivative stencils.
The compressed eigenproblem is equivalent to the equations with the
adjoint constraint forces and a zero mass block on the multipliers. -/
theorem main : ∀ {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] E) (C : E →ₗ[ℝ] F),
    let S := C.ker
    ∀ (v : S) (eigenvalue : ℝ),
      (S.orthogonalProjectionOnto (A v) = eigenvalue • v ↔
        ∃ m : F, A v + C.adjoint m = eigenvalue • (v : E)) ∧
      (A v = eigenvalue • (v : E) → S.orthogonalProjectionOnto (A v) = eigenvalue • v) ∧
      (A v ∈ S → S.orthogonalProjectionOnto (A v) = eigenvalue • v → A v = eigenvalue • (v : E)) := by sorry

end OMA.S_mo_29958
