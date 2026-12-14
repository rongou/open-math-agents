import OMAStatements.S_oeis_a232442

-- Reduction oeis-a232442.R1 of oeis-a232442.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (214 < n, n ≤ 611); H2 is the open tail n > 611.
-- Witness search (Math Forge triage, independently re-verified with kit/search/b38.py, exact integers): holds for 215 ≤ n ≤ 611.
-- H1 is the finite range n ≤ 611; H2 (n > 611) is the open tail.

namespace OMA.R_oeis_a232442_R1

open OMA.S_oeis_a232442

/-- Finite range: the statement for `214 < n` and `n ≤ 611`. -/
def H1 : Prop := ∀ n : ℕ, 214 < n → n ≤ 611 → ∃ k m : ℕ, 0 < k ∧ k < n ∧ m = ArithmeticFunction.sigma 1 k + Nat.totient (n - k) ∧ (m * Nat.nth Nat.Prime (m - 1) - 1).Prime ∧ (m * Nat.nth Nat.Prime (m - 1) + 1).Prime

/-- Open tail: the statement for every `n > 611`. -/
def H2 : Prop := ∀ n : ℕ, 611 < n → ∃ k m : ℕ, 0 < k ∧ k < n ∧ m = ArithmeticFunction.sigma 1 k + Nat.totient (n - k) ∧ (m * Nat.nth Nat.Prime (m - 1) - 1).Prime ∧ (m * Nat.nth Nat.Prime (m - 1) + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a232442.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 611
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a232442_R1

-- Refiled 2026-12-02 on a fresh batch branch (earlier attempt was not merged).
