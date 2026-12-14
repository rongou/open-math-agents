import OMAStatements.S_oeis_a347708
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a347708.main) := fun h => absurd (h 3 (by norm_num)) (by decide +kernel)
