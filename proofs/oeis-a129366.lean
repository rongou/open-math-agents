import OMAStatements.S_oeis_a129366

/-!
The first admissible index already contradicts the recurrence; the kernel evaluates both sides.

This shortens the earlier proof, whose first version came in #25245.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a129366.main) :=
  fun h => absurd (h 6) (by decide +kernel)
