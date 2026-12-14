import OMAStatements.S_oeis_a376465
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376465.main) := fun h => absurd (h 5 (by decide) (by decide) 2 1 (by decide) (by decide)).2 (by decide +kernel)
