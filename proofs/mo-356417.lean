import OMAStatements.S_mo_356417

theorem OMA.solution : type_of% @OMA.S_mo_356417.main := by
  intro n h
  exact lt_of_not_ge fun hn =>
    (by decide : ({1, 210} : Finset ℕ) ≠ {102, 108})
      (h _ hn _ _ (by decide) (by decide) (by decide))
