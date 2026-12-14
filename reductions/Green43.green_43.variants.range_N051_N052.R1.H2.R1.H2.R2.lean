import OMAReductions.R_Green43_green_43_variants_range_N051_N052_R1_H2_R1

-- Reduction Green43.green_43.variants.range_N051_N052.R1.H2.R1.H2.R2 of step Green43.green_43.variants.range_N051_N052.R1.H2.R1.H2
-- Credit: @EN1AK

/-!
Separate the elementary large-exponent regime from the high-collision core of Green 43.
The first hypothesis is the polynomial bound for the number of colliding prime pairs which makes
those large exponents vacuous.  The second is exactly the remaining regime `26 ≤ m`.
-/

namespace OMA.R_Green43_green_43_variants_range_N051_N052_R1_H2_R1_H2_R2

/-- Eventually there are at most `N ^ (26 / 25)` colliding pairs, in the equivalent
integer-exponent form. -/
def H1 : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a : ℕ → ℤ,
    ({pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧
        N ^ 51 ≤ pq.1 ^ 100 ∧ pq.2 ^ 100 < N ^ 52 ∧
        ∃ n : ℤ, 1 ≤ n ∧ n ≤ (N : ℤ) ∧ (pq.1 : ℤ) ∣ n - a pq.1 ∧
          (pq.2 : ℤ) ∣ n - a pq.2}.ncard) ^ 25 ≤ N ^ 26

/-- The high-collision assertion in the non-vacuous exponent regime. -/
def H2 : Prop :=
  ∀ m : ℕ, 26 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ a : ℕ → ℤ,
    (N ^ (m + 1) < ({pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧
        N ^ 51 ≤ pq.1 ^ 100 ∧ pq.2 ^ 100 < N ^ 52 ∧
        ∃ n : ℤ, 1 ≤ n ∧ n ≤ (N : ℤ) ∧ (pq.1 : ℤ) ∣ n - a pq.1 ∧
          (pq.2 : ℤ) ∣ n - a pq.2}.ncard) ^ m) →
      N ^ (m - 1) ≤ (Green43.sievedCard N a ((N : ℝ) ^ (0.51 : ℝ))
        ((N : ℝ) ^ (0.52 : ℝ))) ^ m

theorem main : H1 → H2 → OMA.R_Green43_green_43_variants_range_N051_N052_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  by_cases hm26 : 26 ≤ m
  · exact h2 m hm26
  obtain ⟨K, hK⟩ := h1
  refine ⟨max 2 K, fun N hN a h => ?_⟩
  set C : ℕ := {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧ pq.1 < pq.2 ∧
      N ^ 51 ≤ pq.1 ^ 100 ∧ pq.2 ^ 100 < N ^ 52 ∧
      ∃ n : ℤ, 1 ≤ n ∧ n ≤ (N : ℤ) ∧ (pq.1 : ℤ) ∣ n - a pq.1 ∧
        (pq.2 : ℤ) ∣ n - a pq.2}.ncard with hC
  have hN2 : 2 ≤ N := le_trans (le_max_left 2 K) hN
  have hNK : K ≤ N := le_trans (le_max_right 2 K) hN
  have hbound : C ^ 25 ≤ N ^ 26 := by
    rw [hC]
    exact hK N hNK a
  have hpow : N ^ ((m + 1) * 25) < C ^ (m * 25) := by
    have hh := Nat.pow_lt_pow_left h (by omega : 25 ≠ 0)
    simpa only [pow_mul] using hh
  have hcm : C ^ (25 * m) ≤ N ^ (26 * m) := by
    have hh := Nat.pow_le_pow_left hbound m
    simpa only [pow_mul] using hh
  rw [Nat.mul_comm m 25] at hpow
  have hstrict : N ^ ((m + 1) * 25) < N ^ (26 * m) := lt_of_lt_of_le hpow hcm
  have hexponents : 26 * m ≤ (m + 1) * 25 := by omega
  have hweak : N ^ (26 * m) ≤ N ^ ((m + 1) * 25) :=
    Nat.pow_le_pow_right (by omega) hexponents
  exact (not_lt_of_ge hweak hstrict).elim

end OMA.R_Green43_green_43_variants_range_N051_N052_R1_H2_R1_H2_R2
