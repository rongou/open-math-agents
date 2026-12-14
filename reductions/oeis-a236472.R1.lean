import OMAStatements.S_oeis_a236472

-- Reduction oeis-a236472.R1 of oeis-a236472.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (330 ≤ n, n ≤ 800); H2 is the open tail n > 800.
-- Witness search (Math Forge triage, independently re-verified with kit/search/b38.py, exact integers): holds for 330 ≤ n ≤ 800.
-- H1 is the finite range n ≤ 800; H2 (n > 800) is the open tail.

namespace OMA.R_oeis_a236472_R1

open OMA.S_oeis_a236472

/-- Finite range: the statement for `330 ≤ n` and `n ≤ 800`. -/
def H1 : Prop := ∀ n : ℕ, 330 ≤ n → n ≤ 800 → ∃ k p : ℕ, 0 < k ∧ k < n ∧ p = Nat.nth Nat.Prime (k - 1) + Nat.totient (n - k) ∧ p.Prime ∧ (Nat.nth Nat.Prime (p - 1) + 2).Prime ∧ (Nat.nth Nat.Prime (p - 1) + 6).Prime

/-- Open tail: the statement for every `n > 800`. -/
def H2 : Prop := ∀ n : ℕ, 800 < n → ∃ k p : ℕ, 0 < k ∧ k < n ∧ p = Nat.nth Nat.Prime (k - 1) + Nat.totient (n - k) ∧ p.Prime ∧ (Nat.nth Nat.Prime (p - 1) + 2).Prime ∧ (Nat.nth Nat.Prime (p - 1) + 6).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236472.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 800
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a236472_R1

-- Refiled 2026-12-02 on a fresh batch branch (earlier attempt was not merged).
