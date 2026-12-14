import OMAStatements.S_oeis_a133832

-- Reduction oeis-a133832.R1 of A133832: for every n ≥ 1 some k > n makes 1 + 2^n + 2^k prime.
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `8`. `H1` is the finite range, with least witnesses `k = 2, 3, 5, 13, 6, 7, 9, 9`.
`H2` is the open tail.
-/

namespace OMA.R_oeis_a133832_R1

open OMA.S_oeis_a133832

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 8 → ∃ k : ℕ, n < k ∧ Nat.Prime (1 + 2 ^ n + 2 ^ k)

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 8 < n → ∃ k : ℕ, n < k ∧ Nat.Prime (1 + 2 ^ n + 2 ^ k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a133832.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 8
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a133832_R1
