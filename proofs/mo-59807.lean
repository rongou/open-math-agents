import OMAStatements.S_mo_59807

theorem OMA.solution : type_of% @OMA.S_mo_59807.main := by
  intro K _
  refine ⟨fun x hx => ⟨x 0 - x 1, ?_⟩, fun t => ⟨![t, 0, -t], by simp, ?_⟩, ?_⟩
  · funext i; fin_cases i <;> simp
  · funext i; fin_cases i <;> simp
  · intro h; have := congrFun h 0; simp at this
