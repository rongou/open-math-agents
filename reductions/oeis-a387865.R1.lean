import OMAStatements.S_oeis_a387865

-- Reduction oeis-a387865.R1 of oeis-a387865.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (4 < n, n ≤ 10000); H2 is the open tail n > 10000.
-- Search (kit/search/b31.py): holds for 5 ≤ n ≤ 10^5 (Stewart criterion, exact sieve).
-- H1 is the finite range n ≤ 10000; H2 (n > 10000) is the open tail.

namespace OMA.R_oeis_a387865_R1

open OMA.S_oeis_a387865

/-- Finite range: the statement for `4 < n` and `n ≤ 10000`. -/
def H1 : Prop := ∀ n : ℕ, 4 < n → n ≤ 10000 → ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * n

/-- Open tail: the statement for every `n > 10000`. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → ∃ p p' q : ℕ, IsNextPrime p p' ∧ IsPractical q ∧ p + p' + q = 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a387865.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a387865_R1
