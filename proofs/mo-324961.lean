import OMAStatements.S_mo_324961

open OMA.S_mo_324961

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_324961.main) := by
  intro h
  have hn : NaturalOnH0 0 1 1 := by
    intro a
    simp [comp, scale, scalar]
  obtain ⟨s, rfl, hs⟩ := h 0 1 1 hn
  have he := congrArg Prod.snd (hs (0, 1))
  norm_num [comp, scale, scalar] at he
