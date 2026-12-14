import FormalConjectures.GreensOpenProblems.«14»

-- Reduction Green14.W_3_27_eq.R1 of Green Problem 14, the value W(3, 27) = 770
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# `W(3, 27) = 770`: the lower bound is known, the upper bound is open

* `H1` is the lower bound `W(3, 27) ≥ 770` of Ahmed, Kullmann and Snevily (2014, Table 2), the
  sibling row `Green14.W_3_27_lower` word for word. It has a merged proof
  (`proofs/Green14.W_3_27_lower.lean`, PR 395 by @Deldor14), an explicit good partition.
* `H2` is the upper bound `W(3, 27) ≤ 770`, which Ahmed, Kullmann and Snevily conjectured. It is
  open: no matching upper bound is known (the same conjecture fails for `r = 29` and `r = 30`,
  the merged rows `Green14.W_3_29_eq` and `Green14.W_3_30_eq`).
-/

namespace OMA.R_Green14_W_3_27_eq_R1

/-- The lower bound of Ahmed, Kullmann and Snevily. -/
def H1 : Prop := Green14.W 3 27 ≥ 770

/-- The open upper bound. -/
def H2 : Prop := Green14.W 3 27 ≤ 770

theorem main : H1 → H2 → type_of% @Green14.W_3_27_eq := by
  intro h1 h2
  exact le_antisymm h2 h1

end OMA.R_Green14_W_3_27_eq_R1
