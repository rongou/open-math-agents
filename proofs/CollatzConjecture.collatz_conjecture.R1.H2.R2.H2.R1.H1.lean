-- Credit: @aaddbda
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/11c0371472634b423843126e682338bed473c4bc/reductions/CollatzConjecture.collatz_conjecture.R1.H2.R2.H2.R1.lean (via LTS Wiki)
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R1
import Mathlib

private theorem smallGaps (a b : ℕ) (ha : 1 ≤ a) (ha' : a < 6)
    (hb : 1 ≤ b) (hb' : b < 8) :
    0 < (2 : ℤ) ^ (a + b + 1) - 27 →
      ¬ ((2 : ℤ) ^ (a + b + 1) - 27) ∣
        (9 + 3 * (2 : ℤ) ^ a + (2 : ℤ) ^ a * (2 : ℤ) ^ b) := by
  interval_cases a <;> interval_cases b <;> decide +kernel

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R1.H1 := by
  intro bs D C hlen hpos hD hdvd
  rcases bs with _ | ⟨a, bs⟩
  · simp at hlen
  rcases bs with _ | ⟨b, bs⟩
  · simp at hlen
  have hnil : bs = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
  subst bs
  have ha : 1 ≤ a := hpos a (by simp)
  have hb : 1 ≤ b := hpos b (by simp)
  have hDform : D = (2 : ℤ) ^ (a + b + 1) - 27 := by
    dsimp only [D]
    simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
      add_zero, zero_add]
    ring
  have hCform : C = 9 + 3 * (2 : ℤ) ^ a + (2 : ℤ) ^ a * (2 : ℤ) ^ b := by
    dsimp only [C]
    simp only [List.cons_append, List.nil_append, List.foldr_cons, List.foldr_nil] <;> ring
  have hpow : (2 : ℤ) ^ (a + b + 1) = 2 * (2 : ℤ) ^ a * (2 : ℤ) ^ b := by
    rw [pow_succ, pow_add] <;> ring
  rw [hDform] at hD
  rw [hDform, hCform] at hdvd
  have hdivR : (2 : ℤ) ^ (a + b + 1) - 27 ∣ 45 + 6 * (2 : ℤ) ^ a := by
    obtain ⟨z, hz⟩ := hdvd
    refine ⟨2 * z - 1, ?_⟩
    calc
      45 + 6 * (2 : ℤ)^a = 2 * (9 + 3 * (2 : ℤ)^a + (2 : ℤ)^a * (2 : ℤ)^b) - ((2 : ℤ)^(a+b+1) - 27) := by rw [hpow]; ring
      _ = ((2 : ℤ)^(a+b+1) - 27) * (2*z-1) := by rw [hz]; ring
  have hRpos : (0 : ℤ) < 45 + 6 * (2 : ℤ) ^ a := by positivity
  by_cases hlarge : 6 ≤ a
  · by_cases hb1 : b = 1
    · subst b
      have hrem : 0 < 2 * (2 : ℤ) ^ a + 72 := by positivity
      have hpow' : (2 : ℤ) ^ (a + 1 + 1) = 4 * (2 : ℤ)^a := by
        rw [pow_succ, pow_succ] <;> ring
      have hlt : 2 * (2 : ℤ) ^ a + 72 < (2 : ℤ) ^ (a + 1 + 1) - 27 := by
        have hp : (64 : ℤ) ≤ (2 : ℤ) ^ a := by
          calc (64 : ℤ) = (2 : ℤ) ^ 6 := by norm_num
            _ ≤ (2 : ℤ) ^ a := pow_le_pow_right₀ (by norm_num) hlarge
        rw [hpow']
        nlinarith
      have hdivrem : (2 : ℤ) ^ (a + 1 + 1) - 27 ∣ 2 * (2 : ℤ) ^ a + 72 := by
        obtain ⟨z,hz⟩ := hdivR
        refine ⟨z - 1, ?_⟩
        calc
          2 * (2 : ℤ)^a + 72 = (45 + 6 * (2 : ℤ)^a) - ((2 : ℤ)^(a+1+1) - 27) := by rw [hpow']; ring
          _ = ((2 : ℤ)^(a+1+1) - 27) * (z-1) := by rw [hz]; ring
      have hle := Int.le_of_dvd hrem hdivrem
      omega
    · have hbge : 2 ≤ b := by omega
      have hp : (64 : ℤ) ≤ (2 : ℤ) ^ a := by
        calc (64 : ℤ) = (2 : ℤ) ^ 6 := by norm_num
          _ ≤ (2 : ℤ) ^ a := pow_le_pow_right₀ (by norm_num) hlarge
      have hpow : (2 : ℤ) ^ (a + b + 1) = (2 : ℤ) ^ a * (2 : ℤ) ^ (b + 1) := by
        rw [show a + b + 1 = a + (b + 1) by omega, pow_add]
      have hbpow : (8 : ℤ) ≤ (2 : ℤ) ^ (b + 1) := by
        have : 3 ≤ b + 1 := by omega
        calc (8 : ℤ) = (2 : ℤ) ^ 3 := by norm_num
          _ ≤ (2 : ℤ) ^ (b + 1) := by exact pow_le_pow_right₀ (by norm_num) this
      have hgt : 45 + 6 * (2 : ℤ) ^ a < (2 : ℤ) ^ a * (2 : ℤ) ^ (b + 1) - 27 := by
        have hmul := mul_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ a)
          (by linarith : (0 : ℤ) ≤ (2 : ℤ) ^ (b + 1) - 8)
        nlinarith
      have hle := Int.le_of_dvd hRpos hdivR
      rw [hpow] at hle hD
      omega
  · have hasmall : a < 6 := by omega
    by_cases hbsmall : b < 8
    · exact smallGaps a b ha hasmall hb hbsmall hD hdvd
    · have hbge : 8 ≤ b := by omega
      have hpow : (2 : ℤ) ^ (a + b + 1) = (2 : ℤ) ^ a * (2 : ℤ) ^ (b + 1) := by
        rw [show a + b + 1 = a + (b + 1) by omega, pow_add]
      have hapow : (2 : ℤ) ≤ (2 : ℤ) ^ a := by
        calc (2 : ℤ) = (2 : ℤ) ^ 1 := by norm_num
          _ ≤ (2 : ℤ) ^ a := pow_le_pow_right₀ (by norm_num) ha
      have hbpow : (512 : ℤ) ≤ (2 : ℤ) ^ (b + 1) := by
        have : 9 ≤ b + 1 := by omega
        calc (512 : ℤ) = (2 : ℤ) ^ 9 := by norm_num
          _ ≤ (2 : ℤ) ^ (b + 1) := by exact pow_le_pow_right₀ (by norm_num) this
      have hgt : 45 + 6 * (2 : ℤ) ^ a < (2 : ℤ) ^ a * (2 : ℤ) ^ (b + 1) - 27 := by
        have hpupper : (2 : ℤ) ^ a ≤ 32 := by
          have : a ≤ 5 := by omega
          calc (2 : ℤ) ^ a ≤ (2 : ℤ) ^ 5 := by exact pow_le_pow_right₀ (by norm_num) this
            _ = 32 := by norm_num
        have hmul := mul_nonneg (by nlinarith : (0 : ℤ) ≤ (2 : ℤ) ^ a - 2)
          (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ (b + 1))
        nlinarith
      have hle := Int.le_of_dvd hRpos hdivR
      rw [hpow] at hle hD
      omega
