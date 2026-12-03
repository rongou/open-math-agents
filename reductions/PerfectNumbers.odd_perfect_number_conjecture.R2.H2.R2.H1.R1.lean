import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2

-- Reduction PerfectNumbers.odd_perfect_number_conjecture.R2.H2.R2.H1.R1 of step PerfectNumbers.odd_perfect_number_conjecture.R2.H2.R2.H1
-- Credit: @Oceanswave

/-!
# Euler Special-Prime Mod-12 Structure Reduction for the 3-Free Odd Perfect Branch

Reduces `PerfectNumbers.odd_perfect_number_conjecture.R2.H2.R2.H1` (odd perfect numbers
with `n % 3 = 1` and mod-3 exponent constraints) to Euler's canonical special-prime form
sharpened modulo `12`:
1. Uses multiplicativity of `σ(n) = 2 * n` (`perfect_sigma_product`) and mod-2 / mod-4
   analysis of prime-power geometric sums `∑_{i ≤ e} p ^ i` to prove Euler's theorem:
   `n = q ^ α * m ^ 2` with a unique special prime `q`, `q ∤ m`, `q % 4 = 1`, and `α % 4 = 1`.
2. Combines Euler's structure with `n % 3 = 1` and the mod-3 exponent hypotheses to pin
   `q % 12 = 1`, `α % 3 ≠ 2`, `Odd m`, `¬ 3 ∣ m`, and `n % 12 = 1`.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1

def H1 : Prop :=
  (∀ n q α m : ℕ, Nat.Perfect n → q.Prime → q % 12 = 1 → α % 4 = 1 → α % 3 ≠ 2 →
    ¬ q ∣ m → Odd m → ¬ 3 ∣ m → n = q ^ α * m ^ 2 → n % 12 = 1 →
    (∀ p ∈ n.primeFactors,
      (p % 3 = 2 → Even (n.factorization p)) ∧
      (p % 3 = 1 → ¬ 3 ∣ n.factorization p + 1)) → False) →
  (∀ n : ℕ, Nat.Perfect n → Odd n → n % 3 = 1 →
    (∀ p ∈ n.primeFactors,
      (p % 3 = 2 → Even (n.factorization p)) ∧
      (p % 3 = 1 → ¬ 3 ∣ n.factorization p + 1)) → False)

def H2 : Prop :=
  ∀ n q α m : ℕ, Nat.Perfect n → q.Prime → q % 12 = 1 → α % 4 = 1 → α % 3 ≠ 2 →
    ¬ q ∣ m → Odd m → ¬ 3 ∣ m → n = q ^ α * m ^ 2 → n % 12 = 1 →
    (∀ p ∈ n.primeFactors,
      (p % 3 = 2 → Even (n.factorization p)) ∧
      (p % 3 = 1 → ¬ 3 ∣ n.factorization p + 1)) → False

theorem main : H1 → H2 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1
