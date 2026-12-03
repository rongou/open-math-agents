import OMAStatements.S_oeis_a259916

-- Reduction oeis-a259916.R1 of oeis-a259916.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 100); H2 is the open tail n > 100.
-- Search (kit/search/b26.py, exact integers): a witness k ≤ 10^6 exists for n ≤ 106; n = 107 is the first n with no witness k ≤ 10^6 (unresolved, not a counterexample).
-- H1 is the finite range n ≤ 100; H2 (n > 100) is the open tail.

namespace OMA.R_oeis_a259916_R1

open OMA.S_oeis_a259916

/-- Finite range: the statement for `0 < n` and `n ≤ 100`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 100 → ∃ k : ℕ, 0 < k ∧ IsSquare (∑ d ∈ k.divisors, d) ∧ IsSquare (Nat.totient (k * n))

/-- Open tail: the statement for every `n > 100`. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → ∃ k : ℕ, 0 < k ∧ IsSquare (∑ d ∈ k.divisors, d) ∧ IsSquare (Nat.totient (k * n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259916.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 100
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a259916_R1
