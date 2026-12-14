import OMAStatements.S_oeis_a098699

-- Reduction oeis-a098699.R1 of A098699: for every k ≥ 2 the least antiderivative of 2k exists and is at most k^2.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `8`. `H1` is the finite range, with witnesses `x = 4, 9, 15, 21, 35, 33, 39` (products of two primes summing to `2k`).
`H2` is the open tail.
-/

namespace OMA.R_oeis_a098699_R1

open OMA.S_oeis_a098699

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ k : ℕ, 2 ≤ k → k ≤ 8 → 0 < a (2 * k) ∧ a (2 * k) ≤ k ^ 2

/-- The open tail. -/
def H2 : Prop := ∀ k : ℕ, 8 < k → 0 < a (2 * k) ∧ a (2 * k) ≤ k ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a098699.main := by
  intro h1 h2 k hk
  by_cases h : k ≤ 8
  · exact h1 k hk h
  · exact h2 k (by omega)

end OMA.R_oeis_a098699_R1
