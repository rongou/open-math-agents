import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Order.Star.Real

/-!
# Are SU(2) and SO(3) isomorphic as groups? (Disproof of question remark)

Source: https://mathoverflow.net/questions/279391 (question body and first comment).

In the question body, the author remarks "we also have `SU(2)` but this is isomorphic to
`SO(3)`". As noted in the first comment, `SU(2)` and `SO(3)` are only locally isomorphic
(`SU(2)` is simply connected while `SO(3)` has fundamental group `ℤ/2ℤ`; algebraically,
`SU(2)` has a unique element of order 2 while `SO(3)` has infinitely many).
Here `SU2` is the subgroup of `Matrix.unitaryGroup (Fin 2) ℂ` of determinant `1`, `SO3` is the
subgroup of `Matrix.unitaryGroup (Fin 3) ℝ` (i.e. `O(3)`) of determinant `1`, and `main`
states the question's false claim `Nonempty (SU2 ≃* SO3)` to be disproved.

Credit: @yhay81

Not stated: the main question asking about embeddings `SO(3) → E_7` inducing isomorphisms on
`π₁` and `H³(-; ℚ)`.
-/

namespace OMA.S_mo_279391

/-- The special unitary group `SU(2)` as a subgroup of `U(2)`. -/
def SU2 : Subgroup (Matrix.unitaryGroup (Fin 2) ℂ) where
  carrier := {A | A.1.det = 1}
  mul_mem' {A B} hA hB := by
    change (A.1 * B.1).det = 1
    rw [Matrix.det_mul, hA, hB, mul_one]
  one_mem' := by
    change (1 : Matrix (Fin 2) (Fin 2) ℂ).det = 1
    exact Matrix.det_one
  inv_mem' {A} hA := by
    change A.1.conjTranspose.det = 1
    rw [Matrix.det_conjTranspose, hA, star_one]

/-- The special orthogonal group `SO(3)` as a subgroup of `O(3) = U(3, ℝ)`. -/
def SO3 : Subgroup (Matrix.unitaryGroup (Fin 3) ℝ) where
  carrier := {A | A.1.det = 1}
  mul_mem' {A B} hA hB := by
    change (A.1 * B.1).det = 1
    rw [Matrix.det_mul, hA, hB, mul_one]
  one_mem' := by
    change (1 : Matrix (Fin 3) (Fin 3) ℝ).det = 1
    exact Matrix.det_one
  inv_mem' {A} hA := by
    change A.1.conjTranspose.det = 1
    rw [Matrix.det_conjTranspose, hA, star_one]

/-- The question body's remark claiming that `SU(2)` is isomorphic to `SO(3)`. -/
theorem main : Nonempty (SU2 ≃* SO3) := by
  sorry

end OMA.S_mo_279391
