import OMAStatements.S_oeis_a283348

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #26773.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a283348.main) :=
  fun h => absurd (h.2.2.2 6) (by decide +kernel)
