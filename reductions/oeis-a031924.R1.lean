import OMAStatements.S_oeis_a031924

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a031924.R1: Primes followed by a gap of 6, i.e., next prime is p + 6.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a031924_R1

open OMA.S_oeis_a031924

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  {p : ℕ | isGap6Prime p}.Infinite

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  ∀ n : ℕ, 7746 ≤ n → (a (n + 1) : ℝ) < (a n : ℝ) ^ (1 + 1 / (n : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a031924.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a031924_R1
