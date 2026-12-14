import OMAStatements.S_oeis_a265211

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a265211.R1: Squares that become prime when their rightmost digit is removed.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a265211_R1

open OMA.S_oeis_a265211

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  {m : ℕ | m ∈ a265211Set ∧ ∃ x : ℕ, m = (10 * x + 4) ^ 2}.Infinite

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  {m : ℕ | m ∈ a265211Set ∧ ∃ x : ℕ, m = (10 * x + 6) ^ 2}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a265211.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a265211_R1
