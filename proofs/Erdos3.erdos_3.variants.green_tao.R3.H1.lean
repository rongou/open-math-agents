import OMAReductions.R_Erdos3_erdos_3_variants_green_tao_R3
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_green_tao_R3.H1 := by
  rintro ⟨k, C, N₀, hk, hb⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨1 / (k : ℝ), by positivity, ?_⟩
  refine Asymptotics.IsBigO.of_bound (2 * (C : ℝ)) ?_
  rw [eventually_atTop]
  refine ⟨max N₀ 3, fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hNp : (0 : ℝ) < N := by linarith
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNp]
    have := Real.exp_one_lt_d9; linarith
  have hlogp : 0 < Real.log (N : ℝ) := by linarith
  set L : ℕ := Nat.log 2 N with hL
  have hlt : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hL1 : 1 ≤ L := by
    by_contra h0
    have : L = 0 := by omega
    rw [this] at hlt
    have : (N : ℝ) < 2 := by exact_mod_cast hlt
    linarith
  have hlogn : Real.log N < (L + 1 : ℝ) * Real.log 2 := by
    rw [show ((L + 1 : ℝ)) = ((L + 1 : ℕ) : ℝ) by push_cast; ring, ← Real.log_pow]
    exact Real.log_lt_log hNp (by exact_mod_cast hlt)
  have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hlog2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hle : Real.log N ≤ 2 * (L : ℝ) := by nlinarith
  have hb' : (Erdos3.r 4 N : ℝ) ^ k * (L : ℝ) ≤ (C : ℝ) ^ k * (N : ℝ) ^ k := by
    exact_mod_cast hb N hN0
  have hR0 : (0 : ℝ) ≤ (Erdos3.r 4 N : ℝ) := Nat.cast_nonneg _
  set s : ℝ := Real.log N ^ (1 / (k : ℝ)) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hlogp _
  have hsk : s ^ k = Real.log N := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hlogp.le]
    rw [show 1 / (k : ℝ) * (k : ℝ) = 1 by field_simp, Real.rpow_one]
  have hkey : ((Erdos3.r 4 N : ℝ) * s) ^ k ≤ (2 * (C : ℝ) * N) ^ k := by
    rw [mul_pow, hsk]
    have h2k : (2 : ℝ) ≤ 2 ^ k := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    have hRk : (0 : ℝ) ≤ (Erdos3.r 4 N : ℝ) ^ k := by positivity
    have hCN : (0 : ℝ) ≤ (C : ℝ) ^ k * (N : ℝ) ^ k := by positivity
    calc (Erdos3.r 4 N : ℝ) ^ k * Real.log N ≤ (Erdos3.r 4 N : ℝ) ^ k * (2 * (L : ℝ)) :=
          mul_le_mul_of_nonneg_left hle hRk
      _ = 2 * ((Erdos3.r 4 N : ℝ) ^ k * (L : ℝ)) := by ring
      _ ≤ 2 * ((C : ℝ) ^ k * (N : ℝ) ^ k) := by linarith
      _ ≤ 2 ^ k * ((C : ℝ) ^ k * (N : ℝ) ^ k) := mul_le_mul_of_nonneg_right h2k hCN
      _ = (2 * (C : ℝ) * N) ^ k := by ring
  have hroot : (Erdos3.r 4 N : ℝ) * s ≤ 2 * (C : ℝ) * N := by
    by_contra h
    push_neg at h
    have := pow_lt_pow_left₀ h (by positivity) (by omega : k ≠ 0)
    linarith
  have hneg : Real.log N ^ (-(1 / (k : ℝ))) = s⁻¹ := by
    rw [Real.rpow_neg hlogp.le]
  rw [Real.norm_of_nonneg hR0]
  have hT0 : (0 : ℝ) ≤ (N : ℝ) * Real.log N ^ (-(1 / (k : ℝ))) := by
    rw [hneg]; positivity
  rw [Real.norm_of_nonneg hT0, hneg]
  rw [show 2 * (C : ℝ) * ((N : ℝ) * s⁻¹) = (2 * (C : ℝ) * N) / s by ring, le_div_iff₀ hs0]
  exact hroot
