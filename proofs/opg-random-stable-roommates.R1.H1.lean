import OMAReductions.R_opg_random_stable_roommates_R1
import Mathlib

open OMA.S_opg_random_stable_roommates

theorem OMA.solution : OMA.R_opg_random_stable_roommates_R1.H1 := by
  rintro ⟨C, hC, hb⟩
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  refine ⟨1 / (C : ℝ), C, by positivity, hCR, fun n hn he => ?_⟩
  obtain ⟨ht, hlo, hhi⟩ := hb n hn he
  set s : ℕ := Nat.card {I : Instance n // ∃ m, IsStableMatching I m} with hs
  set t : ℕ := Nat.card (Instance n) with htd
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  set q : ℝ := (n : ℝ) ^ (1 / 4 : ℝ) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hnR _
  have hq4 : q ^ 4 = n := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hnR.le]; norm_num
  have hneg : (n : ℝ) ^ (-(1 / 4 : ℝ)) = q⁻¹ := by rw [Real.rpow_neg hnR.le]
  have hP : solvableProb n = (s : ℝ) / t := rfl
  have hlo' : (t : ℝ) ^ 4 ≤ ((C : ℝ) * q * s) ^ 4 := by
    rw [mul_pow, mul_pow, hq4]; exact_mod_cast hlo
  have hhi' : ((s : ℝ) * q) ^ 4 ≤ ((C : ℝ) * t) ^ 4 := by
    rw [mul_pow, mul_pow, hq4]
    have : (n : ℝ) * (s : ℝ) ^ 4 ≤ (C : ℝ) ^ 4 * (t : ℝ) ^ 4 := by exact_mod_cast hhi
    linarith
  have hlo2 : (t : ℝ) ≤ (C : ℝ) * q * s := by
    by_contra h; push_neg at h
    have := pow_lt_pow_left₀ h (by positivity) (by norm_num : (4 : ℕ) ≠ 0); linarith
  have hhi2 : (s : ℝ) * q ≤ (C : ℝ) * t := by
    by_contra h; push_neg at h
    have := pow_lt_pow_left₀ h (by positivity) (by norm_num : (4 : ℕ) ≠ 0); linarith
  rw [hP, hneg]
  constructor
  · rw [show 1 / (C : ℝ) * q⁻¹ = 1 / ((C : ℝ) * q) by field_simp,
      div_le_div_iff₀ (by positivity) htR]
    linarith
  · rw [div_le_iff₀ htR, show (C : ℝ) * q⁻¹ * t = (C : ℝ) * t / q by field_simp,
      le_div_iff₀ hq0]
    linarith
