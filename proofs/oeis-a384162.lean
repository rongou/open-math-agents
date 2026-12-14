import OMAStatements.S_oeis_a384162
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a384162.main) := fun h => absurd (h 2 (by norm_num)) (by decide)
