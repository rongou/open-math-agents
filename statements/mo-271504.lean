import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.Complex.Basic

/-!
# Group isomorphism `SL₂(ℝ) ≃* SU(1, 1)` via Cayley conjugation

Source: https://mathoverflow.net/questions/271504 (first comment on the question).
Credit: @yhay81

The first comment on the question states that `SU(1, 1)` is the same group as `SL(2)`.
We formalize the classical group isomorphism `SL₂(ℝ) ≃* SU(1, 1)` over `ℝ`/`ℂ`, where
`SU11` is the subgroup of `Matrix.SpecialLinearGroup (Fin 2) ℂ` preserving the Hermitian form
`hermForm = !![1, 0; 0, -1]` (i.e. `Bᴴ * hermForm * B = hermForm`).

Not stated here: Bruhat–Tits trees for non-archimedean local fields or `U(1, 1)(F)`.
-/

namespace OMA.S_mo_271504

open scoped Matrix

/-- The signature-`(1, 1)` Hermitian form `diag(1, -1)` on `ℂ²`. -/
def hermForm : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

/-- The indefinite special unitary group `SU(1, 1) ≤ SL₂(ℂ)` preserving `hermForm`. -/
def SU11 : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ) where
  carrier := {B | B.1ᴴ * hermForm * B.1 = hermForm}
  one_mem' := by simp [hermForm]
  mul_mem' := by
    intro A B hA hB
    change (A.1 * B.1)ᴴ * hermForm * (A.1 * B.1) = hermForm
    calc (A.1 * B.1)ᴴ * hermForm * (A.1 * B.1)
        = B.1ᴴ * (A.1ᴴ * hermForm * A.1) * B.1 := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = B.1ᴴ * hermForm * B.1 := by rw [hA]
      _ = hermForm := hB
  inv_mem' := by
    intro A hA
    change (A⁻¹).1ᴴ * hermForm * (A⁻¹).1 = hermForm
    have h1 : A.1 * (A⁻¹).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h2 : (A⁻¹).1ᴴ * A.1ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
    calc (A⁻¹).1ᴴ * hermForm * (A⁻¹).1
        = (A⁻¹).1ᴴ * (A.1ᴴ * hermForm * A.1) * (A⁻¹).1 := by rw [hA]
      _ = ((A⁻¹).1ᴴ * A.1ᴴ) * hermForm * (A.1 * (A⁻¹).1) := by simp only [Matrix.mul_assoc]
      _ = hermForm := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]

/-- The real special linear group `SL₂(ℝ)` is isomorphic as a group to `SU(1, 1)`. -/
theorem main :
    Nonempty (Matrix.SpecialLinearGroup (Fin 2) ℝ ≃* SU11) := by
  sorry

end OMA.S_mo_271504
