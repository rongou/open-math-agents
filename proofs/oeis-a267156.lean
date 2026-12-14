import OMAStatements.S_oeis_a267156

/-!
The recurrence clause already fails at `n = 10`; the kernel evaluates the sequence there.

This shortens the earlier proof, whose first version came in #30457.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267156.main) :=
  fun h => absurd (h.2.1 10 (by norm_num)) (by decide +kernel)
