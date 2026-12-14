import OMAStatements.S_oeis_a338119

/-!
# Second decomposition of A338119

`oeis-a338119` says that the set `S` of integers not represented as `x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2`
with `x + y + 2 * z` a positive power of four has exactly 124 elements and that 10839 is its
greatest element. The first reduction separates the two conjuncts; this one splits along a
different axis, the direction of each bound. Showing that nothing is missed is the search
obligation: at most 124 terms, and no term above 10839. Showing that the count is reached is a
witness obligation: at least 124 terms, and 10839 is one of them. Neither direction implies the
other, and together they give both the cardinality and the greatest element.
-/

namespace OMA.R_oeis_a338119_R2

open OMA.S_oeis_a338119

/-- The search obligation: at most 124 terms, and none above 10839. -/
def H1 : Prop := S.ncard ≤ 124 ∧ ∀ n : ℕ, n ∈ S → n ≤ 10839

/-- The witness obligation: at least 124 terms, and 10839 is one of them. -/
def H2 : Prop := 124 ≤ S.ncard ∧ 10839 ∈ S

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338119.main := by
  intro h1 h2
  exact ⟨le_antisymm h1.1 h2.1, h2.2, h1.2⟩

end OMA.R_oeis_a338119_R2
