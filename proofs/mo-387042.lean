import OMAStatements.S_mo_387042
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_387042.main) := fun h =>
  absurd (h 1875 1125 375 (by decide) (by decide) (by decide) (by decide +kernel) (by decide)) (by decide +kernel)
