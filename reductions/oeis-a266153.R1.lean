import OMAStatements.S_oeis_a266153

-- Reduction oeis-a266153.R1 of oeis-a266153.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 1000); H2 is the open tail n > 1000.
-- Search (kit/search/b28.py, exact integers): witness found for every n ≤ 3000 with y ≤ 6041 (two independent searches).
-- H1 is the finite range n ≤ 1000; H2 (n > 1000) is the open tail.

namespace OMA.R_oeis_a266153_R1

open OMA.S_oeis_a266153

/-- Finite range: the statement for `0 < n` and `n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 1000 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ y ^ 3 = x ^ 4 + z ^ 2 + n

/-- Open tail: the statement for every `n > 1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ y ^ 3 = x ^ 4 + z ^ 2 + n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266153.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a266153_R1
