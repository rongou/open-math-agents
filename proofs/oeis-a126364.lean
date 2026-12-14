import OMAStatements.S_oeis_a126364

/-!
Problem: A126364, Number of base 10 n-digit numbers with adjacent digits differing by one or less.
Disproof: at n = 12 the proposed relation fails, as the statement's own documentation records:
a(12) = 1161634 while 3 a(11) - A025565(12) = 3 * 398746 - 34606 = 1161632. The three values
are computed by the kernel from the definitions.

This shortens the earlier proof, whose first version came in #9939.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a126364.main) :=
  fun h => absurd (h 12) (by decide +kernel)
