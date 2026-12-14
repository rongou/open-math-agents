import OMAStatements.S_mo_101522

open OMA.S_mo_101522

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101522.main) := by
  intro h
  -- Both rows together meet the bound -2, but either first row contributes at least -1.
  obtain ⟨π, X, _, hr⟩ := h 2 1 (fun _ _ => 0) (fun _ _ => -1) (fun _ => -2)
    ⟨fun _ _ => true, by intro j; norm_num [Fin.sum_univ_two, bitValue]⟩
  have hf := (hr 0).1 0
  simp at hf
  cases e : X (π 0) 0 <;> norm_num [e, bitValue] at hf
