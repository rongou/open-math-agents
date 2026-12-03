import OMAStatements.S_oeis_a394657

-- Reduction oeis-a394657.R1 of oeis-a394657.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (3 ≤ n, n ≤ 10000); H2 is the open tail n > 10000.
-- Search (kit/search/b31.py): holds for 3 ≤ n ≤ 10^5 (chain built exactly from 2).
-- H1 is the finite range n ≤ 10000; H2 (n > 10000) is the open tail.

namespace OMA.R_oeis_a394657_R1

open OMA.S_oeis_a394657

/-- Finite range: the statement for `3 ≤ n` and `n ≤ 10000`. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n ≤ 10000 → ∃ p q : ℕ, InGrimm p ∧ InGrimm q ∧ p + q = 2 * n

/-- Open tail: the statement for every `n > 10000`. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → ∃ p q : ℕ, InGrimm p ∧ InGrimm q ∧ p + q = 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394657.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a394657_R1
