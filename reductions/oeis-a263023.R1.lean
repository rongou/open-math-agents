import OMAStatements.S_oeis_a263023

-- Reduction oeis-a263023.R1 of oeis-a263023.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 10000); H2 is the open tail n > 10000.
-- Search (kit/search/b28.py, exact integers): holds for n ≤ 10^6 (200-bit mpfr logs; min log-margin 6.7e-6 at n = 983015).
-- H1 is the finite range n ≤ 10000; H2 (n > 10000) is the open tail.

namespace OMA.R_oeis_a263023_R1

open OMA.S_oeis_a263023

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 10000`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 10000 → (prime (n + 1) : ℝ) < (prime n : ℝ) ^ (1 + 1 / (n : ℝ))

/-- Open tail: the statement for every `n > 10000`. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → (prime (n + 1) : ℝ) < (prime n : ℝ) ^ (1 + 1 / (n : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a263023.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a263023_R1
