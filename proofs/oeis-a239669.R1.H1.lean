import OMAReductions.R_oeis_a239669_R1
import Mathlib

namespace OMA.Sol_oeis_a239669_R1_H1

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

theorem omega_two : Ω 2 = 1 := cardFactors_apply_prime Nat.prime_two

theorem omega_four : Ω 4 = 2 := by
  rw [show (4:ℕ) = 2^2 by decide, cardFactors_apply_prime_pow Nat.prime_two]

theorem omega_six : Ω 6 = 2 := by
  rw [show (6:ℕ) = 2*3 by decide, cardFactors_mul (by decide) (by decide),
    cardFactors_apply_prime Nat.prime_two, cardFactors_apply_prime Nat.prime_three]

theorem omega_twelve : Ω 12 = 3 := by
  rw [show (12:ℕ) = 2^2*3 by decide, cardFactors_mul (by decide) (by decide),
    cardFactors_apply_prime_pow Nat.prime_two, cardFactors_apply_prime Nat.prime_three]

theorem omega_mul_ge (a n : ℕ) (ha : a ≠ 0) (hn : 1 < n) : Ω a + 1 ≤ Ω (a*n) := by
  rw [cardFactors_mul ha (by omega)]
  have := cardFactors_pos_iff_one_lt.mpr hn
  omega

end OMA.Sol_oeis_a239669_R1_H1

open ArithmeticFunction OMA.Sol_oeis_a239669_R1_H1
open scoped ArithmeticFunction.Omega

theorem OMA.solution : OMA.R_oeis_a239669_R1.H1 := by
  intro p hp h13
  have h2 : p % 2 = 1 := by
    by_contra h
    have hd : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hp.eq_one_or_self_of_dvd 2 hd with h' | h' <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases hp.eq_one_or_self_of_dvd 3 hd with h' | h' <;> omega
  have hcases : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rcases hcases with h | h | h | h
  · obtain ⟨k, rfl⟩ : ∃ k, p = 12*k+1 := ⟨p/12, by omega⟩
    have e1 : 12*k+1-1 = 12*k := by omega
    have e2 : 12*k+1+1 = 2*(6*k+1) := by omega
    rw [e1, e2]
    have a1 := omega_mul_ge 12 k (by norm_num) (by omega)
    have a2 := omega_mul_ge 2 (6*k+1) (by norm_num) (by omega)
    rw [omega_twelve] at a1
    rw [omega_two] at a2
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, p = 12*k+5 := ⟨p/12, by omega⟩
    have e1 : 12*k+5-1 = 4*(3*k+1) := by omega
    have e2 : 12*k+5+1 = 6*(2*k+1) := by omega
    rw [e1, e2]
    have a1 := omega_mul_ge 4 (3*k+1) (by norm_num) (by omega)
    have a2 := omega_mul_ge 6 (2*k+1) (by norm_num) (by omega)
    rw [omega_four] at a1
    rw [omega_six] at a2
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, p = 12*k+7 := ⟨p/12, by omega⟩
    have e1 : 12*k+7-1 = 6*(2*k+1) := by omega
    have e2 : 12*k+7+1 = 4*(3*k+2) := by omega
    rw [e1, e2]
    have a1 := omega_mul_ge 6 (2*k+1) (by norm_num) (by omega)
    have a2 := omega_mul_ge 4 (3*k+2) (by norm_num) (by omega)
    rw [omega_six] at a1
    rw [omega_four] at a2
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, p = 12*k+11 := ⟨p/12, by omega⟩
    have e1 : 12*k+11-1 = 2*(6*k+5) := by omega
    have e2 : 12*k+11+1 = 12*(k+1) := by omega
    rw [e1, e2]
    have a1 := omega_mul_ge 2 (6*k+5) (by norm_num) (by omega)
    have a2 := omega_mul_ge 12 (k+1) (by norm_num) (by omega)
    rw [omega_two] at a1
    rw [omega_twelve] at a2
    omega
