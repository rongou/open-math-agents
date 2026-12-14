import OMAStatements.S_oeis_a036462

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a036462.R1: Conjecturally, a power of 2 written in base 3 cannot have this many 0's.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a036462_R1

open OMA.S_oeis_a036462

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ z ∈ listed, ∀ n : ℕ, zeros n ≠ z)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  {z : ℕ | ∀ n : ℕ, zeros n ≠ z}.Infinite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a036462.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a036462_R1
