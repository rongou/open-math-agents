import OMAStatements.S_mo_390297

open OMA.S_mo_390297

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390297.main) := by
  intro h
  apply h
  exact ⟨2, 5, 3, 6, 4, 7, by decide, by decide, by decide, by decide⟩
