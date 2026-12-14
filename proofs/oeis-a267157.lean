import OMAStatements.S_oeis_a267157

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #30459.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a267157.main) :=
  fun h => absurd (h.2.1 10) (by decide +kernel)
