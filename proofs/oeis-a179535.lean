import OMAStatements.S_oeis_a179535

/-!
Problem: A179535: Sun's congruences

The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #77994.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a179535.main) :=
  fun h => absurd (h.2.2.1 3) (by decide +kernel)
