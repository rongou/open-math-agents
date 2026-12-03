import OMAStatements.S_oeis_a361301

-- Reduction oeis-a361301.R1 of oeis-a361301.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 10000); H2 is the open tail n > 10000.
-- Search (kit/search/b30.py): holds for n ≤ 10^5 (Stewart criterion for practical numbers, exact sieve).
-- H1 is the finite range n ≤ 10000; H2 (n > 10000) is the open tail.

namespace OMA.R_oeis_a361301_R1

open OMA.S_oeis_a361301

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 10000`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 10000 → ∃ r p : ℕ, IsPrimitivePractical r ∧ p.Prime ∧ 2 * n + 1 = r + p

/-- Open tail: the statement for every `n > 10000`. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → ∃ r p : ℕ, IsPrimitivePractical r ∧ p.Prime ∧ 2 * n + 1 = r + p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361301.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a361301_R1
