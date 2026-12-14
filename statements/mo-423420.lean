import Mathlib.Algebra.Group.Center
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# non centrally free actions of ameanable groups on the hyperfinite III_1 factor

Source: https://mathoverflow.net/questions/423420 (question body, unanswered).
Credit: @yhay81

To make its question concrete, the post introduces the discrete Heisenberg group `Heis_3` of
upper unitriangular `3 × 3` matrices with integer entries and states that its center `Z ⊂ Heis_3`
is isomorphic to `ℤ`.

We define `Heis3Z` as the subgroup of `Matrix.SpecialLinearGroup (Fin 3) ℤ` consisting of upper
unitriangular matrices (`1` on the diagonal and `0` below the diagonal), and state that
`Subgroup.center Heis3Z` is group-isomorphic to `Multiplicative ℤ`.

Not stated here: the hyperfinite `III_1` factor `R`, `Out(R)`, the modular flow `φ`, and the
open question about injective homomorphisms `Heis_3 → Out(R)` intersecting the modular flow.
-/

namespace OMA.S_mo_423420

/-- The discrete Heisenberg group `Heis_3(ℤ)` as the subgroup of upper unitriangular matrices in
`SL(3, ℤ)`. -/
def Heis3Z : Subgroup (Matrix.SpecialLinearGroup (Fin 3) ℤ) where
  carrier := {M | M.1 0 0 = 1 ∧ M.1 1 1 = 1 ∧ M.1 2 2 = 1 ∧
                  M.1 1 0 = 0 ∧ M.1 2 0 = 0 ∧ M.1 2 1 = 0}
  one_mem' := by simp
  mul_mem' := by
    rintro M N ⟨hM00, hM11, hM22, hM10, hM20, hM21⟩ ⟨hN00, hN11, hN22, hN10, hN20, hN21⟩
    simp [Matrix.mul_apply, Fin.sum_univ_three,
      hM00, hM11, hM22, hM10, hM20, hM21, hN00, hN11, hN22, hN10, hN20, hN21]
  inv_mem' := by
    rintro M ⟨h00, h11, h22, h10, h20, h21⟩
    let N : Matrix (Fin 3) (Fin 3) ℤ :=
      !![1, -M.1 0 1, M.1 0 1 * M.1 1 2 - M.1 0 2; 0, 1, -M.1 1 2; 0, 0, 1]
    have hMN : M.1 * N = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [N, Matrix.mul_apply, Fin.sum_univ_three, h00, h11, h22, h10, h20, h21]
      ring
    have hinvM : (M⁻¹).1 * M.1 = 1 := by
      change (M⁻¹ * M).1 = (1 : Matrix.SpecialLinearGroup (Fin 3) ℤ).1
      rw [inv_mul_cancel]
    have hEq : (M⁻¹).1 = N := by
      calc (M⁻¹).1 = (M⁻¹).1 * 1 := (Matrix.mul_one _).symm
        _ = (M⁻¹).1 * (M.1 * N) := by rw [hMN]
        _ = ((M⁻¹).1 * M.1) * N := (Matrix.mul_assoc _ _ _).symm
        _ = 1 * N := by rw [hinvM]
        _ = N := Matrix.one_mul _
    change (M⁻¹).1 0 0 = 1 ∧ (M⁻¹).1 1 1 = 1 ∧ (M⁻¹).1 2 2 = 1 ∧
           (M⁻¹).1 1 0 = 0 ∧ (M⁻¹).1 2 0 = 0 ∧ (M⁻¹).1 2 1 = 0
    rw [hEq]
    simp [N]

/-- The center of the discrete Heisenberg group `Heis_3(ℤ)` is isomorphic to `ℤ`
(written multiplicatively as `Multiplicative ℤ`). -/
theorem main : Nonempty (Subgroup.center Heis3Z ≃* Multiplicative ℤ) := by
  sorry

end OMA.S_mo_423420
