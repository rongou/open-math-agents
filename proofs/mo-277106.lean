import OMAStatements.S_mo_277106
open OMA.S_mo_277106

theorem OMA.solution : type_of% @OMA.S_mo_277106.main :=
  ⟨!![x 0 + x 1, x 4 + x 5; -(x 6 + x 7), x 2 + x 3], fun i j => by
    fin_cases i <;> fin_cases j <;> exact ⟨_, _, by tauto⟩, by simp [Matrix.det_fin_two]; ring⟩
