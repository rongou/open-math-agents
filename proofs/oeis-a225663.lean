import OMAStatements.S_oeis_a225663

/-!
The base-five digits of 1976724 contain two copies of each digit.
At step 9 the vector is [0,2,1]. Step 10 starts the six-cycle at [1,1,1].

This shortens the earlier proof, whose first version came in #36134.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a225663.main) :=
  fun h => absurd (h 1976724 10) (by simp only [OMA.S_oeis_a225663.hasPreperiod]; decide +kernel)
