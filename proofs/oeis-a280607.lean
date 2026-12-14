import OMAStatements.S_oeis_a280607

/-!
The recurrence clause already fails at `n = 6`; the kernel evaluates the sequence there.

This shortens the earlier proof, whose first version came in #54323.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a280607.main) :=
  fun h => absurd (h.2 6 (by norm_num)) (by decide +kernel)
