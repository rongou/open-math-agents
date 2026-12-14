import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Uniformly elliptic symmetric matrix inverse bounds

Source: https://mathoverflow.net/questions/355739 (question body).

In the setting of uniformly elliptic second-order PDEs, the coefficient matrix `A = (a_{ij})`
is a real symmetric `n × n` matrix satisfying the uniform ellipticity condition
`λ I ≤ A ≤ λ⁻¹ I` for a constant `λ > 0`, i.e.
`λ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) ≤ λ⁻¹ * (x ⬝ᵥ x)` for every `x : Fin n → ℝ`.
We state the basic algebraic property of such uniformly elliptic symmetric matrices: `A` is
invertible (`IsUnit A.det`), its inverse `A⁻¹` is symmetric, and `A⁻¹` satisfies the same
uniform ellipticity bounds `λ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A⁻¹ *ᵥ x) ≤ λ⁻¹ * (x ⬝ᵥ x)` for all `x`.

Credit: @yhay81

Not stated here: Lin's `L^p` Hessian estimate `‖D²u‖_{L^p(Ω)} ≤ c ‖f‖_{L^n(Ω)}` for solutions
of the Dirichlet problem `L_a u = -f`, or the further second-derivative estimate the asker
mentions without specifying.
-/

namespace OMA.S_mo_355739

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ),
      0 < lam →
      A.transpose = A →
      (∀ x : Fin n → ℝ,
        lam * dotProduct x x ≤ dotProduct x (A.mulVec x) ∧
        dotProduct x (A.mulVec x) ≤ lam⁻¹ * dotProduct x x) →
      IsUnit A.det ∧
      A⁻¹.transpose = A⁻¹ ∧
      (∀ y : Fin n → ℝ,
        lam * dotProduct y y ≤ dotProduct y (A⁻¹.mulVec y) ∧
        dotProduct y (A⁻¹.mulVec y) ≤ lam⁻¹ * dotProduct y y) := by
  sorry

end OMA.S_mo_355739
