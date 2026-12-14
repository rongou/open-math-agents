import OMAStatements.S_oeis_a317518

/-!
# Second decomposition of A317518

`oeis-a317518` says that the set of highly composite numbers `n` for which `ceil (sqrt n) ^ 2 - n`
is a square has exactly 120 elements and that `7675044034503567507122937600` is its greatest
element. The first reduction separates the two conjuncts; this one splits along the direction of
each bound. The search obligation says that nothing is missed; the witness obligation says that
the count is reached and that the final term is present.
-/

namespace OMA.R_oeis_a317518_R2

open OMA.S_oeis_a317518

/-- The search obligation: at most 120 terms, and none above the last one. -/
def H1 : Prop :=
  terms.ncard ≤ 120 ∧ ∀ n : ℕ, n ∈ terms → n ≤ 7675044034503567507122937600

/-- The witness obligation: at least 120 terms, and the last one is present. -/
def H2 : Prop := 120 ≤ terms.ncard ∧ 7675044034503567507122937600 ∈ terms

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a317518.main := by
  intro h1 h2
  exact ⟨le_antisymm h1.1 h2.1, h2.2, h1.2⟩

end OMA.R_oeis_a317518_R2
