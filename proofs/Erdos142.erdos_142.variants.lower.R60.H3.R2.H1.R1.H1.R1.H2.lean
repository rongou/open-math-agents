import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R60.H3.R2.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R60.H3.R2.H1.R1.H1.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H2 has the same text as hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R60.H3.R2.H1.R1.H1.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos142.erdos_142.variants.lower.R60.H3.R2.H1.R1.H1.R2.H2.lean

open Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2_H1_R1_H1_R1.H2 := by
  intro K ε hK hε
  set M : ℝ := |log (2 * K)| + 1 with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨⌈M ^ (1 / ε)⌉₊ + ⌈1 / ε⌉₊ + 1, ?_⟩
  set C : ℕ := ⌈M ^ (1 / ε)⌉₊ + ⌈1 / ε⌉₊ + 1 with hCdef
  have hC1 : M ^ (1 / ε) ≤ (C : ℝ) := by
    have := Nat.le_ceil (M ^ (1 / ε)); push_cast [hCdef]; linarith [(Nat.cast_nonneg ⌈1 / ε⌉₊ : (0:ℝ) ≤ _)]
  have hC2 : 1 / ε ≤ (C : ℝ) := by
    have := Nat.le_ceil (1 / ε); push_cast [hCdef]; linarith [(Nat.cast_nonneg ⌈M ^ (1 / ε)⌉₊ : (0:ℝ) ≤ _)]
  have hCε : 1 ≤ (C : ℝ) * ε := by
    rwa [div_le_iff₀ hε] at hC2
  have hCM : M ≤ (C : ℝ) ^ ε := by
    calc M = (M ^ (1 / ε)) ^ ε := by
            rw [← Real.rpow_mul hM0, one_div, inv_mul_cancel₀ hε.ne', Real.rpow_one]
      _ ≤ (C : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hC1 hε.le
  intro N r hN hr hlog
  refine ⟨Nat.log 2 N + 1, Nat.lt_pow_succ_log_self (by norm_num) N |>.le, ?_⟩
  set m := Nat.log 2 N + 1 with hm
  have hNm : (N : ℝ) < 2 ^ m := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N
  have hm2N : (2 : ℝ) ^ m ≤ 2 * N := by
    have : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 hN.ne'
    have h' : (2 : ℝ) ^ Nat.log 2 N ≤ N := by exact_mod_cast this
    rw [hm, pow_succ]; linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hlogm : log (N : ℝ) ≤ m := by
    have h1 : log (N : ℝ) < log ((2 : ℝ) ^ m) := Real.log_lt_log hNpos hNm
    rw [Real.log_pow] at h1
    have h2 : log (2 : ℝ) < 1 := by linarith [Real.log_two_lt_d9]
    have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  set L : ℝ := 1 + log (r : ℝ) with hL
  have hlogr : 0 ≤ log (r : ℝ) := Real.log_natCast_nonneg r
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hCLC : 0 ≤ (C : ℝ) * L ^ C := by positivity
  have key : M * L ≤ (m : ℝ) ^ ε := by
    calc M * L ≤ (C : ℝ) ^ ε * L ^ ((C : ℝ) * ε) := by
            apply mul_le_mul hCM _ hL0 (by positivity)
            calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
              _ ≤ L ^ ((C : ℝ) * ε) := Real.rpow_le_rpow_of_exponent_le hL1 hCε
      _ = ((C : ℝ) * L ^ C) ^ ε := by
            rw [Real.mul_rpow (Nat.cast_nonneg C) (by positivity), Real.rpow_mul hL0, Real.rpow_natCast]
      _ ≤ (log (N : ℝ)) ^ ε := Real.rpow_le_rpow hCLC hlog hε.le
      _ ≤ (m : ℝ) ^ ε := Real.rpow_le_rpow (hCLC.trans hlog) hlogm hε.le
  have hbig : log (2 * K * r) < (m : ℝ) ^ ε := by
    have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
    rw [Real.log_mul (by positivity) hrpos.ne']
    have habs : log (2 * K) ≤ |log (2 * K)| := le_abs_self _
    have : |log (2 * K)| * 1 ≤ |log (2 * K)| * L := mul_le_mul_of_nonneg_left hL1 (abs_nonneg _)
    nlinarith
  have hE : 2 * K * r < exp ((m : ℝ) ^ ε) := by
    have hpos : (0 : ℝ) < 2 * K * r := by have : (0:ℝ) < r := by exact_mod_cast hr
                                          positivity
    rw [← Real.exp_log hpos]; exact Real.exp_lt_exp.mpr hbig
  set E := exp ((m : ℝ) ^ ε) with hEdef
  have hEpos : 0 < E := Real.exp_pos _
  rw [Real.exp_neg, ← hEdef]
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have goal' : (r : ℝ) * K * 2 ^ m < N * E := by
    have h1 : (N : ℝ) * (2 * K * r) < N * E := mul_lt_mul_of_pos_left hE hNpos
    have h2 : (2 : ℝ) ^ m * (K * r) ≤ 2 * N * (K * r) := mul_le_mul_of_nonneg_right hm2N (by positivity)
    nlinarith
  have : (r : ℝ) * (K * 2 ^ m * E⁻¹) = (r * K * 2 ^ m) / E := by field_simp
  rw [this, div_lt_iff₀ hEpos]; exact goal'
