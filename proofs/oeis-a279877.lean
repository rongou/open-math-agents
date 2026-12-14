import OMAStatements.S_oeis_a279877

/-!
The recurrence clause already fails at `n = 8`; the kernel evaluates the sequence there.

This shortens the earlier proof, whose first version came in #28213.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a279877.main) :=
  fun h => absurd (h.1 8 (by norm_num)) (by decide +kernel)
