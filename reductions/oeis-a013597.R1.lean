import OMAStatements.S_oeis_a013597

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a013597.R1: a(n) = nextprime(2ⁿ) - 2ⁿ.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a013597_R1

open OMA.S_oeis_a013597

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, ¬ IsSierpinski (a n))

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ n : ℕ, 1 < n → 2 * a n < n ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a013597.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a013597_R1
