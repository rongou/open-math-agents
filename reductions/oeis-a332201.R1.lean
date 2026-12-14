import OMAStatements.S_oeis_a332201

-- Reduction oeis-a332201.R1 of A332201: every integer n ≢ ±4 (mod 9) is a sum of three integer cubes.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `11`. `H1` is the finite range, with witnesses such as `6 = 2³ - 1 - 1`, `11 = 3³ - 2³ - 2³` for `|n| ≤ 11` (negatives by negation).
`H2` is the open tail.
-/

namespace OMA.R_oeis_a332201_R1

open OMA.S_oeis_a332201

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ n : ℤ, |n| ≤ 11 → n % 9 ≠ 4 → n % 9 ≠ 5 → ∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = n

/-- The open tail. -/
def H2 : Prop := ∀ n : ℤ, 11 < |n| → n % 9 ≠ 4 → n % 9 ≠ 5 → ∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a332201.main := by
  intro h1 h2 n h4 h5
  by_cases h : |n| ≤ 11
  · exact h1 n h h4 h5
  · exact h2 n (not_le.mp h) h4 h5

end OMA.R_oeis_a332201_R1
