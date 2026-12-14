import OMAStatements.S_oeis_a072348
set_option maxRecDepth 100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a072348.main) := fun H => by
  have : ({(1, 1), (2, 1), (2, 3), (2, 7), (3, 3), (3, 9), (4, 1), (4, 7), (5, 1), (5, 7), (6, 9), (7, 7), (8, 3), (8, 7), (8, 9), (9, 3)} : Finset _).card ≤ OMA.S_oeis_a072348.a 4416662 :=
    Finset.card_le_card fun rs hrs => by fin_cases hrs <;> exact Finset.mem_filter.2 ⟨by decide, by norm_num⟩
  simp at this
  linarith [H 4416662 (by norm_num)]
