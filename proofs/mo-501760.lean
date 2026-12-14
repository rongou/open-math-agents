import OMAStatements.S_mo_501760
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_501760.main) := fun h => by
  have := h 4 le_rfl ![1, 1, 2, 3] ![2, 1, 3, 1] ![3, 1, 2, 1] ![1, 1, 3, 2] (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  revert this
  decide +kernel
