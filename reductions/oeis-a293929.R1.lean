import OMAStatements.S_oeis_a293929

-- Reduction oeis-a293929.R1 of A293929: Smallest number in base 10 that cannot be collapsed to a single digit using fewer than n plus signs.
-- Credit: @EN1AK
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a293929_R1

open OMA.S_oeis_a293929

/-- The Demers--Stauduhar digital-root conjecture. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∃ x : ℕ, ∀ m < n, ¬ CollapsesWith x m) → a n % 9 = 1

/-- Demers' upper recurrence for consecutive record values. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (∃ x : ℕ, ∀ m < n, ¬ CollapsesWith x m) →
    (a n : ℚ) ≤ ((a (n - 1) : ℚ) - 1) ^ 2 / 3 + (a (n - 2) : ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a293929.main := by
  intro h₁ h₂
  exact ⟨h₁, h₂⟩

end OMA.R_oeis_a293929_R1
