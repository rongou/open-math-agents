import OMAStatements.S_oeis_a082994

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a082994.main) := by
  intro h
  refine absurd (h 288 ?_ ?_ ?_ ⟨504, by decide⟩).1 (by decide +kernel) <;> decide
