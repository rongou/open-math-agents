import OMAStatements.S_mo_225395

open OMA.S_mo_225395

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225395.main) := by
  intro H
  obtain ⟨N, HN⟩ := H (3 / 4) (1 / 2) (by norm_num [Set.mem_Ioo]) (by norm_num [Set.mem_Ioo])
  obtain ⟨T, _, _, htail, _⟩ := HN (2 * (N + 8)) (by omega) (by omega)
    ⟨N + 8, by omega⟩
  obtain ⟨i, _, hlo, hhi, _⟩ := htail
  linarith
