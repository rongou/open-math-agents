import OMAStatements.S_oeis_a270088

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a270088.main) :=
  fun ⟨_, h, _⟩ => absurd (h 5 (by decide)) (by decide +kernel)
