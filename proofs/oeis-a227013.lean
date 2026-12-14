import OMAStatements.S_oeis_a227013

/-!
# Counterexample to the printed closed form for A227013

Source: https://oeis.org/A227013.

At the published offset n = 1 the block is {1}, so a(1) = 1, whereas the
conjectured closed form gives 40. Both values are computed by the kernel.

This shortens the earlier proof, whose first version came in #28333.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a227013.main) :=
  fun h => absurd (h.1 1) (by decide +kernel)
