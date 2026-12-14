import OMAStatements.S_mo_162432

theorem OMA.solution : type_of% @OMA.S_mo_162432.main := by
  have hA : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ_[2]).map PadicInt.toZMod = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hB : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ_[2]).map PadicInt.toZMod
      = !![0, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨!![1, 0; 0, -1], !![0, 1; 1, 0], !![1, -1; 1, 1], ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    | rw [Matrix.isUnit_iff_isUnit_det]; simp [Matrix.det_fin_two]
    | rw [hA]; exact ⟨!![1, 0; 0, 0], by decide, by decide, by decide, by simp⟩
    | rw [hB]; decide