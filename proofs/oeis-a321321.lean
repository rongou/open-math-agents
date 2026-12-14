import OMAStatements.S_oeis_a321321
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a321321.main) := fun h =>
  absurd (h 87 ⟨by norm_num, by decide +kernel⟩ (by decide) (by decide)) (by decide +kernel)
