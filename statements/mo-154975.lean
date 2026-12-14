import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Quaternion

/-!
# Group isomorphism between `SU(2)` and the unit quaternions

Source: https://mathoverflow.net/questions/154975 (fifth comment on the question).
Credit: @yhay81

A comment on the question notes the identification of `SU(2)` with the group of unit
quaternions (used to give a 3-dimensional foliation of `S^{4n-1}` via the diagonal free
action).

We formalize `SU2` as the subgroup of `Matrix.SpecialLinearGroup (Fin 2) ℂ` consisting of
unitary matrices (`Aᴴ * A = 1`), and `UnitQuaternions` as the submonoid/subgroup of
`Quaternion ℝ` with `q.normSq = 1`, and prove that `UnitQuaternions ≃* SU2`.

Not stated here: foliation values `F(S^n)` or foliations of spheres.
-/

namespace OMA.S_mo_154975

open scoped Matrix

/-- The special unitary group `SU(2) ≤ SL₂(ℂ)`. -/
def SU2 : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ) where
  carrier := {A | A.1ᴴ * A.1 = 1}
  one_mem' := by simp
  mul_mem' := by
    intro A B hA hB
    change (A.1 * B.1)ᴴ * (A.1 * B.1) = 1
    calc (A.1 * B.1)ᴴ * (A.1 * B.1)
        = B.1ᴴ * (A.1ᴴ * A.1) * B.1 := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = B.1ᴴ * B.1 := by rw [hA, Matrix.mul_one]
      _ = 1 := hB
  inv_mem' := by
    intro A hA
    change (A⁻¹).1ᴴ * (A⁻¹).1 = 1
    have h1 : A.1 * (A⁻¹).1 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h2 : (A⁻¹).1ᴴ * A.1ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, h1, Matrix.conjTranspose_one]
    calc (A⁻¹).1ᴴ * (A⁻¹).1
        = (A⁻¹).1ᴴ * (A.1ᴴ * A.1) * (A⁻¹).1 := by rw [hA, Matrix.mul_one]
      _ = ((A⁻¹).1ᴴ * A.1ᴴ) * (A.1 * (A⁻¹).1) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, h2, Matrix.mul_one]

/-- The group of unit quaternions `{q : Quaternion ℝ | q.normSq = 1}`. -/
def UnitQuaternions : Submonoid (Quaternion ℝ) where
  carrier := {q | q.normSq = 1}
  one_mem' := by simp
  mul_mem' := by
    intro p q hp hq
    change (p * q).normSq = 1
    rw [map_mul, hp, hq, mul_one]

/-- The unit quaternions are isomorphic as a group/monoid to `SU(2)`. -/
theorem main : Nonempty (UnitQuaternions ≃* SU2) := by
  sorry

end OMA.S_mo_154975
