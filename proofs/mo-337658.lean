import OMAStatements.S_mo_337658

open OMA.S_mo_337658

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337658.main) := by
  intro h
  obtain ⟨m, w, L, he⟩ := h 0 0 (fun _ => 1)
  have hh := he (fun _ => 0)
  simpa [squareFreeForm] using hh
