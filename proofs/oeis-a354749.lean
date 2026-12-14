import OMAStatements.S_oeis_a354749

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a354749.main) := by
  intro h
  exact absurd (h.2.1 2 6 (by decide) (by decide) (by decide +kernel)) (by decide)
