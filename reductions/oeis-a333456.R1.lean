import OMAStatements.S_oeis_a333456

-- Reduction oeis-a333456.R1 of oeis-a333456.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 30); H2 is the open tail n > 30.
-- Witness search (Math Forge triage, independently re-verified with kit/search/b38.py, exact integers): holds for n ≤ 30 (k ≤ 5000).
-- H1 is the finite range n ≤ 30; H2 (n > 30) is the open tail.

namespace OMA.R_oeis_a333456_R1

open OMA.S_oeis_a333456

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 30`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 30 → ∃ k : ℕ, 1 ≤ k ∧ nivenDivisorCount k = n

/-- Open tail: the statement for every `n > 30`. -/
def H2 : Prop := ∀ n : ℕ, 30 < n → ∃ k : ℕ, 1 ≤ k ∧ nivenDivisorCount k = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a333456.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 30
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a333456_R1
