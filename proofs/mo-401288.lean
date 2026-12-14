import OMAStatements.S_mo_401288

open OMA.S_mo_401288

theorem OMA.solution : type_of% @OMA.S_mo_401288.main := by
  refine ⟨?_, ?_, ?_, ?span⟩
  case span =>
    intro A htrace
    rw [Matrix.trace_fin_two] at htrace
    have hdiag : A 1 1 = -A 0 0 := eq_neg_of_add_eq_zero_right htrace
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [E, F, H, smul_eq_mul, hdiag]
  all_goals
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [E, F, H, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
