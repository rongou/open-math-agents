import OMAStatements.S_oeis_a301708
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a301708.main) := fun h => by
  have := h 0
  norm_num [OMA.S_oeis_a301708.a] at this
