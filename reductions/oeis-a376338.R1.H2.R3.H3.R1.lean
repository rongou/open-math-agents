import OMAReductions.R_oeis_a376338_R1_H2_R3
import Mathlib

-- Source: reductions/oeis-a376338.R1.H2.R3.lean

namespace OMA.R_oeis_a376338_R1_H2_R3_H3_R1

open OMA.S_oeis_a376338

def H1 : Prop := ∀ prime height : ℕ, prime.Prime → prime % 16 = 3 → prime % 3 = 1 →
  89 ≤ (2 * prime ^ (2 * height + 1) + 1).primeFactors.card →
  2 ^ ((2 * prime ^ (2 * height + 1) + 1).primeFactors.card + 1) ∣
    prime ^ (2 * height) * (prime - 1) - 2 →
  3 ∣ 2 * prime ^ (2 * height + 1) + 1 →
  (∀ divisor ∈ (2 * prime ^ (2 * height + 1) + 1).primeFactors, divisor = 3 ∨ divisor % 3 = 2) →
  ¬ IsTerm (2 * prime ^ (2 * height + 1))

def H2 : Prop := ∀ prime height : ℕ, prime.Prime → prime % 16 = 3 → prime % 3 ≠ 1 →
  89 ≤ (2 * prime ^ (2 * height + 1) + 1).primeFactors.card →
  2 ^ ((2 * prime ^ (2 * height + 1) + 1).primeFactors.card + 1) ∣
    prime ^ (2 * height) * (prime - 1) - 2 →
  (∀ divisor ∈ (2 * prime ^ (2 * height + 1) + 1).primeFactors, divisor = 3 ∨ divisor % 3 = 2) →
  ¬ IsTerm (2 * prime ^ (2 * height + 1))

theorem main : H1 → H2 → OMA.R_oeis_a376338_R1_H2_R3.H3 := by
  intro first second prime height primality residue many _ restrictions term
  have odd : prime ≠ 2 := by omega
  have equation := OMA.R_oeis_a376338_R1_H2_R3.even_power_equation (exponent := 2 * height) primality odd term
  have adic : 2 ^ ((2 * prime ^ (2 * height + 1) + 1).primeFactors.card + 1) ∣
      prime ^ (2 * height) * (prime - 1) - 2 := by
    have total := OMA.R_oeis_a376338_R1_H2_R3.two_power_divides_totient
      (show Odd (2 * prime ^ (2 * height + 1) + 1) from ⟨_, rfl⟩)
    rw [equation, show 2 * ((2 * prime ^ (2 * height + 1) + 1).totient + 1) - 2 =
      2 * (2 * prime ^ (2 * height + 1) + 1).totient by omega, pow_succ']
    exact Nat.mul_dvd_mul_left 2 total
  by_cases one : prime % 3 = 1
  · have power : prime ^ (2 * height + 1) % 3 = 1 % 3 := by
      rw [Nat.pow_mod, one, one_pow]
    exact first prime height primality residue one many adic (by omega) restrictions term
  · exact second prime height primality residue one many adic restrictions term

end OMA.R_oeis_a376338_R1_H2_R3_H3_R1
