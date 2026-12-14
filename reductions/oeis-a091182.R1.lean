import OMAStatements.S_oeis_a091182

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a091182.R1: Number of ways to write n = x + y (x >= y > 0) with xy - 1 and xy + 1 both prime.

Each hypothesis below is one top-level conjunct of the statement's `main`, copied
verbatim; `main` reassembles them, so nothing is weakened and no range is shortened.
-/

namespace OMA.R_oeis_a091182_R1

open OMA.S_oeis_a091182

/-- Step H1: conjunct 1 of the statement's `main`, copied verbatim -/
def H1 : Prop :=
  (∀ n : ℕ, 3120 < n → ∃ x y : ℕ, 0 < y ∧ y ≤ x ∧ n = x + y ∧ primePair 1 x y)

/-- Step H2: conjunct 2 of the statement's `main`, copied verbatim -/
def H2 : Prop :=
  (∀ m : ℕ, 0 < m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even ((m - 1) * n) → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ primePair m x y)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a091182.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a091182_R1
