import OMAStatements.S_oeis_a241656

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a241656.R1: Smallest semiprime, sp, such that 2n - sp is a semiprime, or a(n)=0 if there is no such sp.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a241656_R1

open OMA.S_oeis_a241656

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, Even n → 22 < n → IsSumOfTwoSemiprimes n)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ n : ℕ, Even n → 0 < n → (¬ IsSumOfTwoSemiprimes n ↔ n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 22))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a241656.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a241656_R1
