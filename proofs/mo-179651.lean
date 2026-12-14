import OMAStatements.S_mo_179651
import Mathlib

open OMA.S_mo_179651
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator BigOperators

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179651.main) := by
  intro h
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]
  have hM : 0 ≤ M := by
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 0]
    rw [show M = A.conjTranspose * A by ext i j; fin_cases i <;> fin_cases j <;> norm_num [M, A, Matrix.mul_apply, Fin.sum_univ_two]]
    exact (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  have hv (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) : sqrtTrace ![a, 1 - a] = 2 * Real.sqrt (a * (1 - a) / 2) := by
    let r := Real.sqrt (a * (1 - a) / 2)
    have hr : r ^ 2 = a * (1 - a) / 2 := Real.sq_sqrt (div_nonneg (mul_nonneg ha (sub_nonneg.2 ha1)) (by norm_num))
    have hB : 0 ≤ r • M := Matrix.nonneg_iff_posSemidef.2 ((Matrix.nonneg_iff_posSemidef.1 hM).smul (by positivity))
    have he : r • M * (r • M) = covariance ![a, 1 - a] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [M, Matrix.mul_apply, Fin.sum_univ_two, covariance, Matrix.diagonal_apply, Matrix.vecMulVec_apply] <;> nlinarith
    rw [sqrtTrace, CFC.sqrt_unique he hB]
    change (r • M).trace = 2 * r
    simp [M, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; ring
  -- These endpoints give the same rational square root, sqrt (1/9).
  let v (a : ℝ) : Fin 2 → ℝ := ![a, 1 - a]
  have simplex {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) : InSimplex (v a) := by
    constructor
    · intro i; fin_cases i <;> simp [v, ha, hb]
    · simp [v, Fin.sum_univ_two]
  have hh := h 2 (v (1 / 3)) (v (2 / 3)) (1 / 2)
    (simplex (by norm_num) (by norm_num)) (simplex (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
  have mid : (1 / 2 : ℝ) • v (1 / 3) + (1 - 1 / 2 : ℝ) • v (2 / 3) = v (1 / 2) := by
    funext i; fin_cases i <;> norm_num [v]
  simp (disch := norm_num) only [mid, v, hv] at hh
  have bound : Real.sqrt (1 / 8 : ℝ) < 13 / 36 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  norm_num [Fin.sum_univ_two] at hh bound
  linarith only [hh, bound]
