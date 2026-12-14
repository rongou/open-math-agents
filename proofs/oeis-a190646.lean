import OMAStatements.S_oeis_a190646

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #51287.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a190646.main) :=
  fun h => absurd (h 3 (by decide) (by decide) 19) (by decide +kernel)
