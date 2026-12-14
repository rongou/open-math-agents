import OMAStatements.S_mo_350476

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350476.main) :=
  fun h => absurd (h PUnit) (by decide)
