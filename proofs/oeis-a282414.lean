import OMAStatements.S_oeis_a282414

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #26688.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282414.main) :=
  fun h => absurd (h.2.2.1 5) (by decide +kernel)
