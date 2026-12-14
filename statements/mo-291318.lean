import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Support of measure with CUE-characteristic polynomial density

Source: https://mathoverflow.net/questions/291318
Credit: @yhay81

The question studies the CUE characteristic polynomial `Z_N(z) = det(I - z U_N)` on the unit circle
`𝕋` for a unitary matrix `U_N` (`U_Nᴴ * U_N = 1`), noting that `log |Z_N(e^{iθ})|` blows up at the
eigenvalues of `U_N`. We formalize the foundational spectral property of unitary matrices:
(1) every complex eigenvalue `λ : ℂ` of a unitary matrix `U : Matrix (Fin n) (Fin n) ℂ` lies on
the unit circle (`‖λ‖ = 1`);
(2) consequently, every complex root `z : ℂ` of `Matrix.det (1 - z • U) = 0` satisfies `‖z‖ = 1`.
-/

namespace OMA.S_mo_291318

open Matrix

theorem main :
    ∀ (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ),
      Uᴴ * U = 1 →
      (∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 → Matrix.mulVec U v = μ • v → ‖μ‖ = 1) ∧
      (∀ z : ℂ, Matrix.det (1 - z • U) = 0 → ‖z‖ = 1) := by
  sorry

end OMA.S_mo_291318
