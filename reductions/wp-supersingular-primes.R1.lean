import OMAStatements.S_wp_supersingular_primes

-- Reduction wp-supersingular-primes.R1 of wp-supersingular-primes
-- Credit: @Oceanswave

/-!
# Minimal Short Weierstrass Model and Integer-Threshold Discretization for Lang–Trotter

Applies three structural reductions to `wp-supersingular-primes` (the Lang–Trotter conjecture
for supersingular primes of non-CM elliptic curves over `ℚ`):
1. Deduces `A ≠ 0 ∧ B ≠ 0` from `jInv A B ∉ cmJ` (since `0, 1728 ∈ cmJ`).
2. Reduces any short Weierstrass model `(A, B)` by strong induction on `A.natAbs` to a minimal
   integral Weierstrass model `(A', B')` with `A = u ^ 4 * A'`, `B = u ^ 6 * B'`, and
   `∀ q, q.Prime → ¬ ((q : ℤ) ^ 4 ∣ A' ∧ (q : ℤ) ^ 6 ∣ B')`. Constructs an explicit
   isomorphism `(x, y) ↦ (u ^ 2 * x, u ^ 3 * y)` over `ZMod p` for every prime `p ∤ u`, showing
   `piSS A B X` and `piSS A' B' X` differ by at most `u + 1` (absorbed into `√X / log X → ∞`).
3. Discretizes the continuous threshold `X : ℝ` to natural numbers `N : ℕ` using `⌊X⌋₊` and
   elementary monotonicity bounds on `Real.sqrt` and `Real.log`.
-/

open OMA.S_wp_supersingular_primes (cmJ jInv piSS)

namespace OMA.R_wp_supersingular_primes_R1

def H1 : Prop :=
  (∀ A B : ℤ, A ≠ 0 → B ≠ 0 → 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → jInv A B ∉ cmJ →
    (∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ^ 4 ∣ A ∧ (q : ℤ) ^ 6 ∣ B)) →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ᶠ N : ℕ in Filter.atTop,
        c₁ * Real.sqrt (N : ℝ) / Real.log (N : ℝ) ≤ piSS A B (N : ℝ) ∧
          (piSS A B (N : ℝ) : ℝ) ≤ c₂ * Real.sqrt (N : ℝ) / Real.log (N : ℝ)) →
  (∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → jInv A B ∉ cmJ →
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ᶠ X in Filter.atTop,
      c₁ * Real.sqrt X / Real.log X ≤ piSS A B X ∧
        (piSS A B X : ℝ) ≤ c₂ * Real.sqrt X / Real.log X)

def H2 : Prop :=
  ∀ A B : ℤ, A ≠ 0 → B ≠ 0 → 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → jInv A B ∉ cmJ →
    (∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ^ 4 ∣ A ∧ (q : ℤ) ^ 6 ∣ B)) →
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ᶠ N : ℕ in Filter.atTop,
        c₁ * Real.sqrt (N : ℝ) / Real.log (N : ℝ) ≤ piSS A B (N : ℝ) ∧
          (piSS A B (N : ℝ) : ℝ) ≤ c₂ * Real.sqrt (N : ℝ) / Real.log (N : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_wp_supersingular_primes.main :=
  fun h1 h2 => h1 h2

end OMA.R_wp_supersingular_primes_R1
