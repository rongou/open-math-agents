import OMAStatements.S_oeis_a031934

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a031934.R1: Lower prime of a pair of consecutive primes having a difference of 16.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a031934_R1

open OMA.S_oeis_a031934

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  gap16Set.Infinite

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (Nat.nth IsGap16Prime n) ^ n < (Nat.nth IsGap16Prime (n - 1)) ^ (n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a031934.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a031934_R1

-- Re-pushed after the first check run failed to start.
