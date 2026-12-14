import OMAStatements.S_oeis_a127081

/-!
# Second decomposition of A127081

`oeis-a127081` records two values of the one-sided kissing number `B`: `a 5 = 32` and
`a 24 = 144855`, where `a n = B (n - 1)` and `B` is the supremum of the sizes of admissible
configurations. The first reduction separates the two dimensions; this one splits along the
direction of each bound. A lower bound is a construction: place that many non-overlapping unit
spheres touching the central one, an explicit geometric configuration depending only on the
dimension. An upper bound is the geometric impossibility of a larger configuration, which is a
statement about all configurations in that dimension. Neither direction is implied by the other,
and since `B` is a supremum both are needed to identify the value.
-/

namespace OMA.R_oeis_a127081_R2

open OMA.S_oeis_a127081

/-- The construction side: configurations of 32 and 144855 spheres exist. -/
def H1 : Prop := 32 ≤ a 5 ∧ 144855 ≤ a 24

/-- The impossibility side: no larger configuration exists. -/
def H2 : Prop := a 5 ≤ 32 ∧ a 24 ≤ 144855

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a127081.main := by
  intro h1 h2
  exact ⟨le_antisymm h2.1 h1.1, le_antisymm h2.2 h1.2⟩

end OMA.R_oeis_a127081_R2
