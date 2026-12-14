import OMAStatements.S_mo_488028
import Mathlib

namespace H488028
open Polynomial OMA.S_mo_488028

theorem cubic (a b c d e f : ℂ) : (C a * X - C b) * (C c * X - C d) * (C e * X - C f) =
    C (a*c*e) * X^3 + C (-(a*c*f+a*d*e+b*c*e)) * X^2 + C (a*d*f+b*c*f+b*d*e) * X + C (-(b*d*f)) := by
  simp only [map_mul, map_neg, map_add]; ring

theorem cubic_coeff (a b c d e f : ℂ) (k : ℕ) : ((C a * X - C b) * (C c * X - C d) * (C e * X - C f)).coeff k =
    if k = 0 then -(b*d*f) else if k = 1 then a*d*f+b*c*f+b*d*e else if k = 2 then -(a*c*f+a*d*e+b*c*e)
    else if k = 3 then a*c*e else 0 := by
  rw [cubic]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  rcases k with _ | _ | _ | _ | k <;> simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem key (u v : Fin 4 → Fin 4 → ℂ) : (A u v).det + (At u v).det =
      0 - (dt u v 1 0 0 2 * dt u v 0 1 2 0 * dt u v 2 1 1 3 * dt u v 1 2 3 1 * dt u v 0 3 3 2 * dt u v 3 0 2 3)
      + (dt u v 1 0 0 2 * dt u v 0 1 2 0 * dt u v 1 2 2 3 * dt u v 2 1 3 2 * dt u v 0 3 3 1 * dt u v 3 0 1 3)
      + (dt u v 1 0 0 3 * dt u v 0 1 3 0 * dt u v 2 1 1 3 * dt u v 1 2 3 1 * dt u v 0 2 2 3 * dt u v 2 0 3 2)
      - (dt u v 1 0 0 3 * dt u v 0 1 3 0 * dt u v 0 2 2 1 * dt u v 2 0 1 2 * dt u v 1 3 3 2 * dt u v 3 1 2 3)
      + (dt u v 2 0 0 3 * dt u v 0 2 3 0 * dt u v 0 1 1 2 * dt u v 1 0 2 1 * dt u v 1 3 3 2 * dt u v 3 1 2 3)
      - (dt u v 2 0 0 3 * dt u v 0 2 3 0 * dt u v 0 1 1 3 * dt u v 1 0 3 1 * dt u v 1 2 2 3 * dt u v 2 1 3 2)
      - (dt u v 0 1 1 2 * dt u v 1 0 2 1 * dt u v 0 2 2 3 * dt u v 2 0 3 2 * dt u v 0 3 3 1 * dt u v 3 0 1 3)
      + (dt u v 0 1 1 3 * dt u v 1 0 3 1 * dt u v 0 2 2 1 * dt u v 2 0 1 2 * dt u v 0 3 3 2 * dt u v 3 0 2 3)
      + (dt u v 0 1 2 3 * dt u v 1 0 3 2 * dt u v 1 2 0 3 * dt u v 2 1 3 0 * dt u v 2 0 1 3 * dt u v 0 2 3 1)
      - (dt u v 0 1 3 2 * dt u v 1 0 2 3 * dt u v 1 2 3 0 * dt u v 2 1 0 3 * dt u v 2 0 3 1 * dt u v 0 2 1 3) := by
  rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [A, At, pp, pt, Fin.prod_univ_four, lin, cubic_coeff, Fin.succAbove]
  simp only [dt]
  ring

end H488028

open Polynomial OMA.S_mo_488028 H488028

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_488028.main := by
  intro u v h
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h03 := h 0 3 (by decide)
  have h12 := h 1 2 (by decide)
  have h13 := h 1 3 (by decide)
  have h23 := h 2 3 (by decide)
  have hs01 : dt u v 1 0 0 1 = -(dt u v 0 1 1 0) := by simp only [dt]; ring
  have hs02 : dt u v 2 0 0 2 = -(dt u v 0 2 2 0) := by simp only [dt]; ring
  have hs03 : dt u v 3 0 0 3 = -(dt u v 0 3 3 0) := by simp only [dt]; ring
  have hs12 : dt u v 2 1 1 2 = -(dt u v 1 2 2 1) := by simp only [dt]; ring
  have hs13 : dt u v 3 1 1 3 = -(dt u v 1 3 3 1) := by simp only [dt]; ring
  have hs23 : dt u v 3 2 2 3 = -(dt u v 2 3 3 2) := by simp only [dt]; ring
  have hbt : betat u v = beta u v := by
    simp only [beta, betat, Fin.prod_univ_four]
    simp only [show ¬ ((0:Fin 4) < 0) by decide, show ((0:Fin 4) < 1) by decide, show ((0:Fin 4) < 2) by decide,
      show ((0:Fin 4) < 3) by decide, show ¬ ((1:Fin 4) < 0) by decide, show ¬ ((1:Fin 4) < 1) by decide,
      show ((1:Fin 4) < 2) by decide, show ((1:Fin 4) < 3) by decide, show ¬ ((2:Fin 4) < 0) by decide,
      show ¬ ((2:Fin 4) < 1) by decide, show ¬ ((2:Fin 4) < 2) by decide, show ((2:Fin 4) < 3) by decide,
      show ¬ ((3:Fin 4) < 0) by decide, show ¬ ((3:Fin 4) < 1) by decide, show ¬ ((3:Fin 4) < 2) by decide,
      show ¬ ((3:Fin 4) < 3) by decide, if_true, if_false]
    rw [hs01, hs02, hs03, hs12, hs13, hs23]; ring
  rw [D, Dt, hbt, ← add_div, key]
  simp only [Cr, beta, Fin.prod_univ_four]
  simp only [show ¬ ((0:Fin 4) < 0) by decide, show ((0:Fin 4) < 1) by decide, show ((0:Fin 4) < 2) by decide,
      show ((0:Fin 4) < 3) by decide, show ¬ ((1:Fin 4) < 0) by decide, show ¬ ((1:Fin 4) < 1) by decide,
      show ((1:Fin 4) < 2) by decide, show ((1:Fin 4) < 3) by decide, show ¬ ((2:Fin 4) < 0) by decide,
      show ¬ ((2:Fin 4) < 1) by decide, show ¬ ((2:Fin 4) < 2) by decide, show ((2:Fin 4) < 3) by decide,
      show ¬ ((3:Fin 4) < 0) by decide, show ¬ ((3:Fin 4) < 1) by decide, show ¬ ((3:Fin 4) < 2) by decide,
      show ¬ ((3:Fin 4) < 3) by decide, if_true, if_false]
  rw [hs01, hs02, hs03, hs12, hs13, hs23]
  generalize dt u v 0 1 1 0 = d01 at *
  generalize dt u v 0 2 2 0 = d02 at *
  generalize dt u v 0 3 3 0 = d03 at *
  generalize dt u v 1 2 2 1 = d12 at *
  generalize dt u v 1 3 3 1 = d13 at *
  generalize dt u v 2 3 3 2 = d23 at *
  field_simp
  ring

