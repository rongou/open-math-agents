import OMAStatements.S_oeis_a394750

/-!
# Third decomposition of A394750

`oeis-a394750` records two values of a record-setting sequence: `a 23 = 752293` and
`a 24 = 1354363`. The first reduction lists the two claims, and the second settles them with
finite comparisons against candidate sets; this one splits along the direction of each bound.
Making the term at least that large is a statement about the records that precede it, while
making it at most that large is a statement about the ones that do not, so neither direction is
implied by the other.
-/

namespace OMA.R_oeis_a394750_R3

open OMA.S_oeis_a394750

/-- The fourth term is reached: at least 23 records come before 752293, and at least 24 before
1354363. -/
def H1 : Prop := 752293 ≤ a 23 ∧ 1354363 ≤ a 24

/-- No further record: the values are upper bounds for those indices. -/
def H2 : Prop := a 23 ≤ 752293 ∧ a 24 ≤ 1354363

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394750.main := by
  intro h1 h2
  exact ⟨le_antisymm h2.1 h1.1, le_antisymm h2.2 h1.2⟩

end OMA.R_oeis_a394750_R3
