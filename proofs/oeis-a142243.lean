import OMAStatements.S_oeis_a142243

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #44156.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a142243.main) :=
  fun h => absurd (h 3) (by decide +kernel)
