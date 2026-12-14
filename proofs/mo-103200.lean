import OMAStatements.S_mo_103200

open OMA.S_mo_103200

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103200.main) := by
  intro h
  obtain ⟨y, hy⟩ := h 1
  omega
