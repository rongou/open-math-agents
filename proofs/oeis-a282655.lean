import OMAStatements.S_oeis_a282655

/-!
The statement is false at the instance below, which is the original proof's counterexample; the kernel evaluates it.

This shortens the earlier proof, whose first version came in #23112.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282655.main) :=
  fun h => absurd (h.1 7 (by norm_num)) (by decide +kernel)
