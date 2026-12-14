import OMAStatements.S_oeis_a282800

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #34849.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282800.main) :=
  fun h => absurd (h.1 5 (by norm_num)) (by decide +kernel)
