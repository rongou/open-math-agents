import OMAStatements.S_oeis_a037197

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a037197.R1: Numbers k such that tau(sigma(k)) = tau(k) where tau(k) is the number of divisors of k and sigma(k) their sum.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a037197_R1

open OMA.S_oeis_a037197

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  S.Infinite

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ^ 6 < n → a n < n ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a037197.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a037197_R1
