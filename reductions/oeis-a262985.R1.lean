import OMAStatements.S_oeis_a262985

-- Reduction oeis-a262985.R1 of oeis-a262985.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (3 < n, n ≤ 10000); H2 is the open tail n > 10000.
-- Search (kit/search/b28.py, exact integers): holds for 4 ≤ n ≤ 10^6.
-- H1 is the finite range n ≤ 10000; H2 (n > 10000) is the open tail.

namespace OMA.R_oeis_a262985_R1

open OMA.S_oeis_a262985

/-- Finite range: the statement for `3 < n` and `n ≤ 10000`. -/
def H1 : Prop := ∀ n : ℕ, 3 < n → n ≤ 10000 → 0 < a n

/-- Open tail: the statement for every `n > 10000`. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → 0 < a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262985.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a262985_R1
