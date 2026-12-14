import OMAStatements.S_oeis_a139474

/-! Shortening of the A139474 disproof at n = 1: 3 is prime but does not divide a 1 = 1. -/

open OMA.S_oeis_a139474 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a139474.main) := by
  intro h
  have := (h 1 le_rfl).2
  norm_num [prime, a, b] at this
