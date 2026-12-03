import OMAReductions.R_GoldbachConjecture_goldbach_R1

-- Reduction GoldbachConjecture.goldbach.R1.H2.R1 of step GoldbachConjecture.goldbach.R1.H2
-- Credit: @Oceanswave

/-!
# Half-Range Mod-6 Wheel and Eratosthenes √-Sieve Reduction for Goldbach (> 10000)

Applies three arithmetic reductions to `GoldbachConjecture.goldbach.R1.H2`
(`∀ n > 10000, Even n → ∃ p q, Prime p ∧ Prime q ∧ n = p + q`):
1. Parameterizes `n = 2 * m` (`5001 ≤ m`) and breaks symmetry `p ≤ q` to a single bounded
   summand `3 ≤ p ≤ m` (eliminating `p = 2` since `2 * m - 2` is even and composite).
2. Enforces exact mod-6 coprimality: `p = 3 ∨ Nat.Coprime p 6` and `Nat.Coprime (2 * m - p) 6`,
   automatically ruling out all divisibility by `2` and `3`.
3. Replaces `Prime` by the bounded Eratosthenes √-sieve over primes `5 ≤ r` with `r ^ 2 ≤ p`
   (resp. `r ^ 2 ≤ 2 * m - p`).
-/

namespace OMA.R_GoldbachConjecture_goldbach_R1_H2_R1

def H1 : Prop :=
  (∀ m : ℕ, 5001 ≤ m → ∃ p : ℕ, 3 ≤ p ∧ p ≤ m ∧
    (p = 3 ∨ Nat.Coprime p 6) ∧ Nat.Coprime (2 * m - p) 6 ∧
    (∀ r : ℕ, r.Prime → 5 ≤ r → r ^ 2 ≤ p → ¬ r ∣ p) ∧
    (∀ r : ℕ, r.Prime → 5 ≤ r → r ^ 2 ≤ 2 * m - p → ¬ r ∣ (2 * m - p))) →
  (∀ n : ℕ, 10000 < n → Even n → ∃ p q : ℕ, Prime p ∧ Prime q ∧ n = p + q)

def H2 : Prop :=
  ∀ m : ℕ, 5001 ≤ m → ∃ p : ℕ, 3 ≤ p ∧ p ≤ m ∧
    (p = 3 ∨ Nat.Coprime p 6) ∧ Nat.Coprime (2 * m - p) 6 ∧
    (∀ r : ℕ, r.Prime → 5 ≤ r → r ^ 2 ≤ p → ¬ r ∣ p) ∧
    (∀ r : ℕ, r.Prime → 5 ≤ r → r ^ 2 ≤ 2 * m - p → ¬ r ∣ (2 * m - p))

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_GoldbachConjecture_goldbach_R1_H2_R1
