import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Complex.Basic

namespace OMA.S_mo_439582

/-- The Minkowski quadratic form of signature `(9, 1)` on `ℝ^10 ≅ 𝔥_2(𝕆)`:
`Q(v) = -∑_{i < 9} v_i^2 + v_9^2`. -/
noncomputable def minkowskiQ91 : QuadraticForm ℝ (Fin 10 → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (fun i : Fin 10 => if i.val < 9 then (-1 : ℝ) else 1)

/-- The standard faithful `ℝ`-algebra embedding `ℍ ↪ M_2(ℂ)` sending
`a + bi + cj + dk` to `[[a + bi, c + di], [-c + di, a - bi]]`. -/
noncomputable def quatToMat2C : Quaternion ℝ →+* Matrix (Fin 2) (Fin 2) ℂ where
  toFun q :=
    !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩;
       ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> rfl
  map_mul' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> rfl
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> ring

/-- The blockwise embedding `M_2(ℍ) ↪ M_4(ℂ)` induced by `quatToMat2C`. -/
noncomputable def mat2QuatToMat4C :
    Matrix (Fin 2) (Fin 2) (Quaternion ℝ) →+* Matrix (Fin 4) (Fin 4) ℂ where
  toFun M := Matrix.of fun i j =>
    quatToMat2C (M ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩)
      ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;> simp [Matrix.one_apply, quatToMat2C]
  map_mul' A B := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four,
      map_add, map_mul, Matrix.add_apply]
    exact (add_assoc _ _ _).symm
  map_zero' := by
    ext i j
    simp
  map_add' A B := by
    ext i j
    simp

/-- The quaternionic special linear group `SL_2(ℍ)`: the subgroup of `GL_2(ℍ)` consisting of
matrices of Study / Dieudonné determinant `1` (i.e., determinant `1` under `M_2(ℍ) ↪ M_4(ℂ)`). -/
def SL2H : Subgroup (Matrix (Fin 2) (Fin 2) (Quaternion ℝ))ˣ where
  carrier := {M | (mat2QuatToMat4C M.val).det = 1}
  mul_mem' {A B} hA hB := by
    change (mat2QuatToMat4C (A.val * B.val)).det = 1
    rw [map_mul, Matrix.det_mul, hA, hB, one_mul]
  one_mem' := by
    change (mat2QuatToMat4C 1).det = 1
    rw [map_one, Matrix.det_one]
  inv_mem' {A} hA := by
    change (mat2QuatToMat4C A⁻¹.val).det = 1
    have hmul : (mat2QuatToMat4C A.val).det * (mat2QuatToMat4C A⁻¹.val).det = 1 := by
      rw [← Matrix.det_mul, ← map_mul, A.mul_inv, map_one, Matrix.det_one]
    rw [hA, one_mul] at hmul
    exact hmul

/-- Affirmative answer to MathOverflow 439582: there exists a finite subgroup
`H ≤ Spin(9, 1) ≅ SL_2(𝕆)` that does not embed into `SL_2(ℍ)` (and in particular is not contained
in any copy of `SL_2(ℍ)` inside `SL_2(𝕆)`). -/
theorem main :
    ∃ H : Subgroup (spinGroup minkowskiQ91),
      Finite H ∧ ¬ ∃ f : H →* SL2H, Function.Injective f := by
  sorry

end OMA.S_mo_439582
