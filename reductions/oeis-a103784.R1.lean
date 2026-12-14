import OMAStatements.S_oeis_a103784

-- Reduction oeis-a103784.R1 of A103784: for every k ≥ 2 some n ≤ prime(k)^2 makes P(k) * n - 1 prime (strong conjecture).
-- Credit: @Blueteeth0711
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Split at `10`. `H1` is the finite range, with the least `n = 1, 1, 2, 1, 1, 2, 2, 3, 6` for `k = 2, ..., 10`.
`H2` is the open tail.
-/

namespace OMA.R_oeis_a103784_R1

open OMA.S_oeis_a103784

/-- The conjecture on the finite range, with explicit witnesses. -/
def H1 : Prop := ∀ k : ℕ, 2 ≤ k → k ≤ 10 → ∃ n : ℕ, 1 ≤ n ∧ n ≤ pr k ^ 2 ∧ (primorial (pr k) * n - 1).Prime

/-- The open tail. -/
def H2 : Prop := ∀ k : ℕ, 10 < k → ∃ n : ℕ, 1 ≤ n ∧ n ≤ pr k ^ 2 ∧ (primorial (pr k) * n - 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a103784.main := by
  intro h1 h2 k hk
  by_cases h : k ≤ 10
  · exact h1 k hk h
  · exact h2 k (by omega)

end OMA.R_oeis_a103784_R1
