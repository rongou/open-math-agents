import OMAStatements.S_oeis_a233204

-- Reduction oeis-a233204.R2 of A233204: Number of ways to write n = k + m with 0 < k < m such that 2^k * prime(m) + 3 is prime.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- main proves the case k = 1 outright: if 2 * prime(n-1) + 3 is prime, take (k, m) = (1, n - 1).
-- The remaining n are split by p = prime(n-1) mod 5. If p % 5 = 1, then 5 divides 2p + 3 > 5,
-- so k = 1 can never work there (H1 needs some k >= 2). H2 covers the other residues with
-- 2p + 3 composite.

namespace OMA.R_oeis_a233204_R2

/-- n > 3 with prime(n-1) = 1 (mod 5): here k = 1 is impossible, a witness with k >= 2 is needed. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → Nat.nth Nat.Prime (n - 2) % 5 = 1 →
    ∃ k m : ℕ, 0 < k ∧ k < m ∧ k + m = n ∧ (2 ^ k * Nat.nth Nat.Prime (m - 1) + 3).Prime

/-- n > 3 with prime(n-1) not 1 (mod 5) and 2 * prime(n-1) + 3 composite. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → Nat.nth Nat.Prime (n - 2) % 5 ≠ 1 →
    ¬ (2 * Nat.nth Nat.Prime (n - 2) + 3).Prime →
    ∃ k m : ℕ, 0 < k ∧ k < m ∧ k + m = n ∧ (2 ^ k * Nat.nth Nat.Prime (m - 1) + 3).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a233204.main := by
  intro h1 h2 n hn
  by_cases hp : (2 * Nat.nth Nat.Prime (n - 2) + 3).Prime
  · refine ⟨1, n - 1, by omega, by omega, by omega, ?_⟩
    have e : n - 1 - 1 = n - 2 := by omega
    rw [e, pow_one]
    exact hp
  · by_cases h5 : Nat.nth Nat.Prime (n - 2) % 5 = 1
    · exact h1 n hn h5
    · exact h2 n hn h5 hp

end OMA.R_oeis_a233204_R2
