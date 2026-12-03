import OMAStatements.S_oeis_a282355

-- Reduction oeis-a282355.R1 of oeis-a282355.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (527 < n, n ≤ 10000); H2 is the open tail n > 10000.
-- Search (kit/search/b29.py): holds for 528 ≤ n ≤ 2·10^5 (exact sieve).
-- H1 is the finite range n ≤ 10000; H2 (n > 10000) is the open tail.

namespace OMA.R_oeis_a282355_R1

open OMA.S_oeis_a282355

/-- Finite range: the statement for `527 < n` and `n ≤ 10000`. -/
def H1 : Prop := ∀ n : ℕ, 527 < n → n ≤ 10000 → ∃ j p q : ℕ, j.Prime ∧ p.Prime ∧ q.Prime ∧ n = Nat.nth Nat.Prime (j - 1) + p * q

/-- Open tail: the statement for every `n > 10000`. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → ∃ j p q : ℕ, j.Prime ∧ p.Prime ∧ q.Prime ∧ n = Nat.nth Nat.Prime (j - 1) + p * q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282355.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a282355_R1
