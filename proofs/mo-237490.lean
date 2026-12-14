import OMAStatements.S_mo_237490
import Mathlib

open Matrix

 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237490.main) := by
  intro h
  let d : Fin 2 → ℝ := ![2, 3]
  let U : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  let V : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  have hU : U * U.conjTranspose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hV : V * V.conjTranspose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_two]
  have hchar : U.charpoly = V.charpoly := by
    simp [U, V, Matrix.charpoly, Matrix.det_fin_two]
    ring
  have hw := h 2 d (by intro j; fin_cases j <;> norm_num [d]) U V hU hV hchar
  norm_num [OMA.S_mo_237490.weighted, d, U, V, Matrix.charpoly,
    Matrix.det_fin_two] at hw
  have hc := congrArg (Polynomial.eval (1 : ℂ)) hw
  norm_num at hc
