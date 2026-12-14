import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H1_R2_H2_R1_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R50.H1.R2.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R50.H1.R2.H2.R1.H1.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H2 has the same text as hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R50.H1.R2.H2.R1.H1.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos142.erdos_142.variants.lower.R50.H1.R2.H2.R1.H1.R2.H2.lean

namespace E142Scale

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

theorem exp_neg_two_lt : Real.exp (-2) < 1 / 3 := by
  have h := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num)
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

theorem key (c : ℝ) (hc : 0 < c) (n₀ : ℕ) : ∃ C : ℕ, ∀ N m : ℕ, 0 < m →
    (2 + Real.log (m : ℝ)) ^ C ≤ Real.log (N : ℝ) →
    ∃ n ≥ n₀, N ≤ 2 ^ n ∧ (m : ℝ) * ((2 : ℝ) ^ n * Real.exp (-((n : ℝ) ^ c))) < N := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
  refine ⟨max (n₀ + 1) k, fun N m hm hlog => ?_⟩
  obtain ⟨C, hCdef⟩ : ∃ C : ℕ, C = max (n₀ + 1) k := ⟨_, rfl⟩
  rw [← hCdef] at hlog
  have hC1 : n₀ + 1 ≤ C := hCdef ▸ le_max_left _ _
  have hC2 : k ≤ C := hCdef ▸ le_max_right _ _
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2 + Real.log (m : ℝ) := ⟨_, rfl⟩
  rw [← hx] at hlog
  have hx2 : 2 ≤ x := by
    have := Real.log_natCast_nonneg m
    linarith
  have hn0 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg n₀
  have h2C : (2 : ℝ) ^ C ≤ x ^ C := pow_le_pow_left₀ (by norm_num) hx2 C
  have hCn : (n₀ : ℝ) + 1 ≤ (2 : ℝ) ^ C := by
    have h1 : C < 2 ^ C := Nat.lt_two_pow_self
    have h2 : n₀ + 1 ≤ 2 ^ C := by omega
    exact_mod_cast h2
  have hlogN : (n₀ : ℝ) + 1 ≤ Real.log N := by linarith
  have hNpos : (0 : ℝ) < N := by
    by_contra h
    push_neg at h
    have h0 : (N : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg N)
    rw [h0, Real.log_zero] at hlogN
    linarith
  have hN1 : 1 < N := by
    by_contra h
    have h1 : N ≤ 1 := by omega
    have h2 : (N : ℝ) ≤ 1 := by exact_mod_cast h1
    have := Real.log_nonpos hNpos.le h2
    linarith
  have hN2 : (2 : ℝ) ^ n₀ ≤ N := by
    have h1 : Real.log ((2 : ℝ) ^ n₀) ≤ Real.log N := by
      rw [Real.log_pow]
      nlinarith [log_two_le_one]
    exact (Real.log_le_log_iff (by positivity) hNpos).mp h1
  have hle : N ≤ 2 ^ (max n₀ (Nat.clog 2 N)) :=
    le_trans (Nat.le_pow_clog (by norm_num) N)
      (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  refine ⟨max n₀ (Nat.clog 2 N), le_max_left _ _, hle, ?_⟩
  have h2n : (2 : ℝ) ^ (max n₀ (Nat.clog 2 N)) ≤ 2 * N := by
    rcases max_cases n₀ (Nat.clog 2 N) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
      linarith
    · rw [h]
      have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) hN1
      have hpos : 0 < Nat.clog 2 N := Nat.clog_pos (by norm_num) (by omega)
      have e : 2 ^ (Nat.clog 2 N) = 2 * 2 ^ (Nat.clog 2 N).pred := by
        conv_lhs => rw [← Nat.succ_pred_eq_of_pos hpos]
        rw [pow_succ, mul_comm]
      have h3 : 2 ^ (Nat.clog 2 N) ≤ 2 * N := by omega
      exact_mod_cast h3
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = max n₀ (Nat.clog 2 N) := ⟨_, rfl⟩
  rw [← hn] at h2n hle ⊢
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnlog : Real.log N ≤ n := by
    have hle' : (N : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hle
    have h1 := Real.log_le_log hNpos hle'
    rw [Real.log_pow] at h1
    nlinarith [log_two_le_one]
  have hCc : 1 ≤ (C : ℝ) * c := by
    have h1 : 1 < (k : ℝ) * c := (div_lt_iff₀ hc).mp hk
    have h2 : (k : ℝ) ≤ C := by exact_mod_cast hC2
    nlinarith
  have hxn : x ≤ (n : ℝ) ^ c := by
    have hxC : x ^ C ≤ n := le_trans hlog hnlog
    have h1 : (x ^ C) ^ c ≤ (n : ℝ) ^ c := Real.rpow_le_rpow (by positivity) hxC hc.le
    have h2 : (x ^ C) ^ c = x ^ ((C : ℝ) * c) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    have h3 : x ^ (1 : ℝ) ≤ x ^ ((C : ℝ) * c) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hCc
    rw [Real.rpow_one] at h3
    rw [h2] at h1
    linarith
  have hexp : Real.exp (-((n : ℝ) ^ c)) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hex : (m : ℝ) * Real.exp (-x) = Real.exp (-2) := by
    rw [hx, neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hmpos]
    field_simp
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc (m : ℝ) * ((2 : ℝ) ^ n * Real.exp (-((n : ℝ) ^ c)))
      = (2 : ℝ) ^ n * ((m : ℝ) * Real.exp (-((n : ℝ) ^ c))) := by ring
    _ ≤ (2 : ℝ) ^ n * ((m : ℝ) * Real.exp (-x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hmpos.le) h2pos.le
    _ = (2 : ℝ) ^ n * Real.exp (-2) := by rw [hex]
    _ ≤ 2 * N * Real.exp (-2) := mul_le_mul_of_nonneg_right h2n (Real.exp_pos _).le
    _ < N := by nlinarith [exp_neg_two_lt, Real.exp_pos (-2)]

end E142Scale

open E142Scale in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R2_H2_R1_H1_R1.H2 := by
  exact fun c hc n₀ => key c hc n₀
