import OMAStatements.S_oeis_a086447

-- Reduction oeis-a086447.R1 of A086447: for every n ≥ 1 some k > 0 makes prime(n) divide prime(n+1) + ... + prime(n+k).
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `20`. `H1` is the finite range, with the least `k` for each `n ≤ 20` (`2, 2, 6, 6, 6, 6, 4, 8, 4, 30, ...`).
`H2` is the open tail.
-/

namespace OMA.R_oeis_a086447_R1

open OMA.S_oeis_a086447

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 20 → ∃ k : ℕ, 0 < k ∧ prime n ∣ ∑ i ∈ Finset.Icc 1 k, prime (n + i)

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 20 < n → ∃ k : ℕ, 0 < k ∧ prime n ∣ ∑ i ∈ Finset.Icc 1 k, prime (n + i)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086447.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 20
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a086447_R1
