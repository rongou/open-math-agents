import OMAStatements.S_oeis_a243750

/-! Shortening of the A243750 disproof at n = 998: count 998 < count 995, by kernel evaluation. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a243750.main) := fun h =>
  absurd ((h 998 (by omega)).2 rfl 995 (by omega) (by omega)) (by decide +kernel)
