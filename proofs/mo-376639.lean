import OMAStatements.S_mo_376639
import Mathlib

open Polynomial OMA.S_mo_376639

theorem OMA.cm376639 : Matrix.charmatrix cartanE6 =
    !![X-2, 1, 0, 0, 0, 0; 1, X-2, 1, 0,0,0; 0, 1, X-2, 1, 0, 1; 0,0,1,X-2,1,0; 0,0,0,1,X-2,0; 0,0,1,0,0,X-2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.charmatrix_apply, cartanE6]

theorem OMA.dd376639 : (!![X-2, 1, 0, 0, 0, 0; 1, X-2, 1, 0,0,0; 0, 1, X-2, 1, 0, 1; 0,0,1,X-2,1,0; 0,0,0,1,X-2,0; 0,0,1,0,0,X-2] : Matrix (Fin 6) (Fin 6) ℤ[X]).det
    = (X - 1) * (X - 3) * (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1) := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem OMA.p1_376639 : cartanE6.charpoly = (X - 1) * (X - 3) * (X ^ 4 - 8 * X ^ 3 + 20 * X ^ 2 - 16 * X + 1) := by
  rw [Matrix.charpoly, OMA.cm376639, OMA.dd376639]

theorem OMA.p2_376639 : (cartanE6.map (Int.castRingHom ℝ)).charpoly =
        (X - C 1) * (X - C 3) *
          (X - C (2 - √(2 + √3))) * (X - C (2 - √(2 - √3))) *
          (X - C (2 + √(2 - √3))) * (X - C (2 + √(2 + √3))) := by
  rw [Matrix.charpoly_map, OMA.p1_376639]
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : (√3 : ℝ) ≤ 2 := by nlinarith [Real.sqrt_nonneg 3]
  have hs : (√(2 + √3) : ℝ) ^ 2 = 2 + √3 := Real.sq_sqrt (by positivity)
  have ht : (√(2 - √3) : ℝ) ^ 2 = 2 - √3 := Real.sq_sqrt (by linarith)
  apply Polynomial.funext
  intro r
  simp only [Polynomial.eval_map, eval₂_mul, eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_one,
    eval₂_ofNat, eval_mul, eval_sub, eval_X, eval_C]
  linear_combination (r-1)*(r-3)*h3 + (r-1)*(r-3)*((r-2)^2 - (√(2 - √3))^2)*hs
    + (r-1)*(r-3)*((r-2)^2 - 2 - √3)*ht

theorem OMA.solution : type_of% @OMA.S_mo_376639.main := by
  exact ⟨OMA.p1_376639, OMA.p2_376639⟩
