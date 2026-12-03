import OMAStatements.S_oeis_a263206

-- Reduction oeis-a263206.R1 of oeis-a263206.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 3000); H2 is the open tail n > 3000.
-- Search (kit/search/b28.py, exact integers): holds for 1 ≤ n ≤ 6000 (sieve to 4·10^7, exact primeCounting).
-- H1 is the finite range n ≤ 3000; H2 (n > 3000) is the open tail.

namespace OMA.R_oeis_a263206_R1

open OMA.S_oeis_a263206

/-- Finite range: the statement for `0 < n` and `n ≤ 3000`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 3000 → ∃ q : ℕ, n ^ 2 < q ∧ q < (n + 2) ^ 2 ∧ q.Prime ∧ (Nat.primeCounting q).Prime

/-- Open tail: the statement for every `n > 3000`. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → ∃ q : ℕ, n ^ 2 < q ∧ q < (n + 2) ^ 2 ∧ q.Prime ∧ (Nat.primeCounting q).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a263206.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a263206_R1
