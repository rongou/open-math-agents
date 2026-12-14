import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Norm

/-!
# Explicit computation of the transfer in the representation ring for unitary groups

Source: https://mathoverflow.net/questions/452599
Credit: @yhay81

The question studies the representation ring `R(U(n))` of unitary groups and
in particular the tautological `U(n)`-representation. We formalize the
fundamental properties of the tautological character
`χ(U) = Matrix.trace (U : Matrix (Fin n) (Fin n) ℂ)` on `Matrix.unitaryGroup (Fin n) ℂ`:
1. Conjugation invariance: `χ(V * U * V⁻¹) = χ(U)`.
2. Inverse-conjugation symmetry: `χ(U⁻¹) = star (χ(U))`.
3. Degree bound: `‖χ(U)‖ ≤ n`.
-/

namespace OMA.S_mo_452599

theorem main :
    ∀ (n : ℕ) (U V : Matrix.unitaryGroup (Fin n) ℂ),
      Matrix.trace ((V * U * V⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
        Matrix.trace (U : Matrix (Fin n) (Fin n) ℂ) ∧
      Matrix.trace ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
        star (Matrix.trace (U : Matrix (Fin n) (Fin n) ℂ)) ∧
      ‖Matrix.trace (U : Matrix (Fin n) (Fin n) ℂ)‖ ≤ (n : ℝ) := by
  sorry

end OMA.S_mo_452599
