import OMAStatements.S_mo_260424

open Matrix
open scoped ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_260424.main := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![3/5, 4/5; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![9/25, 12/25; 12/25, 16/25]
  have hB : Aᴴ * A = B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.conj_ofNat, map_ofNat]
  refine ⟨A, B, hB ▸ Matrix.posSemidef_conjTranspose_mul_self A, ?_, 0, ?_⟩
  · rw [hB]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B, Matrix.mul_apply, Fin.sum_univ_two]
  · change ((9 / 25 : ℂ).re) < ‖(3 / 5 : ℂ)‖
    rw [norm_div]
    norm_num [Complex.div_re]
