import OMAStatements.S_oeis_a269043

-- Reduction oeis-a269043.R1 of oeis-a269043.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (3 < n, n ≤ 5000); H2 is the open tail n > 5000.
-- Search (kit/search/b28.py, exact integers): holds for 4 ≤ n ≤ 10^4.
-- H1 is the finite range n ≤ 5000; H2 (n > 5000) is the open tail.

namespace OMA.R_oeis_a269043_R1

open OMA.S_oeis_a269043

/-- Finite range: the statement for `3 < n` and `n ≤ 5000`. -/
def H1 : Prop := ∀ n : ℕ, 3 < n → n ≤ 5000 → ∃ k l : ℕ, 1 ≤ k ∧ k < l ∧ l < n ∧ prime (n + k) + prime (n - k) = prime (n + l) + prime (n - l)

/-- Open tail: the statement for every `n > 5000`. -/
def H2 : Prop := ∀ n : ℕ, 5000 < n → ∃ k l : ℕ, 1 ≤ k ∧ k < l ∧ l < n ∧ prime (n + k) + prime (n - k) = prime (n + l) + prime (n - l)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a269043.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 5000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a269043_R1
