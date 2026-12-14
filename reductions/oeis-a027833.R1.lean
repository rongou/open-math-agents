import OMAStatements.S_oeis_a027833

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a027833.R1: Distances between successive 2s in A001223

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a027833_R1

open OMA.S_oeis_a027833

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, (a n : ℝ) < (Real.log ((Nat.nth Nat.Prime (twinIdx n) + 1 : ℕ) : ℝ)) ^ 2)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ d : ℕ, 1 ≤ d → ∃ n : ℕ, a n = d)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a027833.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a027833_R1
