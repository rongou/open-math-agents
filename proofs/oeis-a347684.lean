import OMAStatements.S_oeis_a347684

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a347684.main) :=
  fun h => absurd (h 1 1 1 le_rfl le_rfl le_rfl) (by decide)
