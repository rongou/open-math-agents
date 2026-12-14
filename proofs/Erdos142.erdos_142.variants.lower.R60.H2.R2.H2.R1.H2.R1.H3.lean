import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R60.H2.R2.H2.R1.H2.R1.H3: hypothesis H3 of reduction Erdos142.erdos_142.variants.lower.R60.H2.R2.H2.R1.H2.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H3 has the same text as hypothesis H3 of reduction Erdos142.erdos_142.variants.lower.R60.H2.R2.H2.R1.H2.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos142.erdos_142.variants.lower.R60.H2.R2.H2.R1.H2.R2.H3.lean

open Filter Real
open scoped Topology

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R60_H2_R2_H2_R1_H2_R1.H3 := by
  intro B
  -- Pick C large enough that:
  -- 1) C ≥ max (B + 1) 2, so log N ≥ C ≥ 2 and (1 + log (q + 1))^C ≤ log N / C
  -- 2) (1 + log (m + 1)) ≤ 1 + log (5 * (q + 1) * (1 + log N))
  --    ≤ (1 + log (q + 1)) + (1 + log 5 + log (1 + log N))
  --    ≤ (log N / C)^(1/C) + (3 + log (1 + log N))
  --    Since C ≥ 2 * B + 2, both terms are ≤ (1/2) * (log N / B)^(1/B) for log N ≥ C!
  have hlim : Tendsto (fun u : ℝ => (3 + Real.log (1 + u)) ^ B / u) atTop (𝓝 0) := by
    by_cases hB0 : B = 0
    · subst hB0
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id
    · have hadd : Tendsto (fun u : ℝ => 1 + u) atTop atTop :=
        tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id
      have hlog : Tendsto (fun u : ℝ => Real.log (1 + u) / (1 + u) ^ (1 / ((B : ℝ) + 1))) atTop (𝓝 0) :=
        ((isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 1 / ((B : ℝ) + 1))).tendsto_div_nhds_zero).comp
          hadd
      have hconst : Tendsto (fun u : ℝ => (3 : ℝ) / (1 + u) ^ (1 / ((B : ℝ) + 1))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by positivity)).comp hadd)
      have h1 : Tendsto (fun u : ℝ => (3 + Real.log (1 + u)) / (1 + u) ^ (1 / ((B : ℝ) + 1))) atTop (𝓝 0) := by
        simpa [add_div] using hconst.add hlog
      have hpow0 : Tendsto (fun u : ℝ => ((3 + Real.log (1 + u)) / (1 + u) ^ (1 / ((B : ℝ) + 1))) ^ B) atTop (𝓝 0) := by
        simpa [zero_pow hB0] using h1.pow B
      have hscaled : Tendsto (fun u : ℝ => (2 : ℝ) * (((3 + Real.log (1 + u)) / (1 + u) ^ (1 / ((B : ℝ) + 1))) ^ B)) atTop (𝓝 0) := by
        simpa using hpow0.const_mul 2
      refine squeeze_zero' ?_ ?_ hscaled
      · refine eventually_atTop.mpr ⟨1, fun u hu => ?_⟩
        have : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
        positivity
      · refine eventually_atTop.mpr ⟨1, fun u hu => ?_⟩
        rw [div_pow, ← Real.rpow_natCast ((1 + u) ^ (1 / ((B : ℝ) + 1))) B,
          ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 + u)]
        have hexp : (1 / ((B : ℝ) + 1)) * (B : ℝ) ≤ 1 := by
          rw [one_div_mul_eq_div, div_le_one (by positivity)]
          linarith
        have hden : (1 + u) ^ ((1 / ((B : ℝ) + 1)) * (B : ℝ)) ≤ 1 + u := by
          conv_rhs => rw [← Real.rpow_one (1 + u)]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
        have hden2 : (1 + u) ^ ((1 / ((B : ℝ) + 1)) * (B : ℝ)) ≤ 2 * u := by linarith
        have hnum_nn : 0 ≤ (3 + Real.log (1 + u)) ^ B := by
          have : 0 ≤ Real.log (1 + u) := Real.log_nonneg (by linarith)
          positivity
        have hdiv := div_le_div_of_nonneg_left hnum_nn (by positivity : 0 < (1 + u) ^ ((1 / ((B : ℝ) + 1)) * (B : ℝ))) hden2
        have hmul := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 2)
        have hlhs : 2 * ((3 + Real.log (1 + u)) ^ B / (2 * u)) = (3 + Real.log (1 + u)) ^ B / u := by ring
        linarith
  set target : ℝ := 1 / (2 * (2 : ℝ) ^ B * ((B : ℝ) + 1))
  have htarget_pos : 0 < target := by positivity
  obtain ⟨U, hU⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds htarget_pos))
  set C : ℕ := max (max (B + 1) (2 ^ B * (B + 1) * 2)) (⌈max U 2⌉₊)
  have hCB : B ≤ C := le_trans (by omega) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hC2 : 2 ≤ C := by
    have h1 : (2 : ℝ) ≤ (⌈max U 2⌉₊ : ℝ) := (le_max_right U 2).trans (Nat.le_ceil _)
    have h2 : 2 ≤ ⌈max U 2⌉₊ := by exact_mod_cast h1
    exact le_trans h2 (le_max_right _ _)
  refine ⟨C, fun N q m hN hm hCcond => ?_⟩
  have h1logq_ge1 : 1 ≤ 1 + Real.log ((q : ℝ) + 1) := by
    have : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) q])
    linarith
  have hlogN_geC : (C : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (1 + Real.log ((q : ℝ) + 1)) ^ C := one_le_pow₀ h1logq_ge1
    have h2 : (C : ℝ) * 1 ≤ (C : ℝ) * (1 + Real.log ((q : ℝ) + 1)) ^ C :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg C)
    linarith
  have hlogN_geU : U ≤ Real.log (N : ℝ) := by
    have h1 : U ≤ (⌈max U 2⌉₊ : ℝ) := le_trans (le_max_left U 2) (Nat.le_ceil _)
    have h2 : (⌈max U 2⌉₊ : ℝ) ≤ (C : ℝ) := by exact_mod_cast le_max_right _ _
    linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    have : (2 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC2
    linarith
  have hm1_le : (m : ℝ) + 1 ≤ 5 * ((q : ℝ) + 1) * (1 + Real.log (N : ℝ)) := by
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    nlinarith
  have hlogm1 : Real.log ((m : ℝ) + 1) ≤ Real.log 5 + Real.log ((q : ℝ) + 1) + Real.log (1 + Real.log (N : ℝ)) := by
    have h1 : Real.log ((m : ℝ) + 1) ≤ Real.log (5 * ((q : ℝ) + 1) * (1 + Real.log (N : ℝ))) :=
      Real.log_le_log (by positivity) hm1_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)] at h1
    exact h1
  have hlog5_le : Real.log 5 ≤ 2 := by
    have h5 : (5 : ℝ) ≤ Real.exp 2 := by
      have he := Real.exp_one_gt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    have := Real.log_le_log (by norm_num) h5
    rwa [Real.log_exp] at this
  have hsum_le : 1 + Real.log ((m : ℝ) + 1) ≤
      (1 + Real.log ((q : ℝ) + 1)) + (3 + Real.log (1 + Real.log (N : ℝ))) := by
    linarith
  have hsum_nn : 0 ≤ 1 + Real.log ((m : ℝ) + 1) := by
    have : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith
  have hA_nn : 0 ≤ 1 + Real.log ((q : ℝ) + 1) := by linarith
  have hB_nn : 0 ≤ 3 + Real.log (1 + Real.log (N : ℝ)) := by
    have : 0 ≤ Real.log (1 + Real.log (N : ℝ)) := Real.log_nonneg (by linarith)
    linarith
  have hpow_split : (1 + Real.log ((m : ℝ) + 1)) ^ B ≤
      (2 : ℝ) ^ B * ((1 + Real.log ((q : ℝ) + 1)) ^ B + (3 + Real.log (1 + Real.log (N : ℝ))) ^ B) := by
    have hmax_le : 1 + Real.log ((m : ℝ) + 1) ≤
        2 * max (1 + Real.log ((q : ℝ) + 1)) (3 + Real.log (1 + Real.log (N : ℝ))) := by
      have h1 := le_max_left (1 + Real.log ((q : ℝ) + 1)) (3 + Real.log (1 + Real.log (N : ℝ)))
      have h2 := le_max_right (1 + Real.log ((q : ℝ) + 1)) (3 + Real.log (1 + Real.log (N : ℝ)))
      linarith
    have hp := pow_le_pow_left₀ hsum_nn hmax_le B
    rw [mul_pow] at hp
    have hmax_pow : (max (1 + Real.log ((q : ℝ) + 1)) (3 + Real.log (1 + Real.log (N : ℝ)))) ^ B ≤
        (1 + Real.log ((q : ℝ) + 1)) ^ B + (3 + Real.log (1 + Real.log (N : ℝ))) ^ B := by
      rcases le_total (1 + Real.log ((q : ℝ) + 1)) (3 + Real.log (1 + Real.log (N : ℝ))) with h | h
      · rw [max_eq_right h]; linarith [pow_nonneg hA_nn B]
      · rw [max_eq_left h]; linarith [pow_nonneg hB_nn B]
    exact le_trans hp (mul_le_mul_of_nonneg_left hmax_pow (by positivity))
  have hterm1 : (B : ℝ) * ((2 : ℝ) ^ B * (1 + Real.log ((q : ℝ) + 1)) ^ B) ≤ Real.log (N : ℝ) / 2 := by
    have hpow_BC : (1 + Real.log ((q : ℝ) + 1)) ^ B ≤ (1 + Real.log ((q : ℝ) + 1)) ^ C :=
      pow_le_pow_right₀ h1logq_ge1 hCB
    have hC_ge : (2 : ℝ) * (2 : ℝ) ^ B * (B : ℝ) ≤ (C : ℝ) := by
      have h1 : 2 ^ B * (B + 1) * 2 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
      have h1R : ((2 ^ B * (B + 1) * 2 : ℕ) : ℝ) ≤ (C : ℝ) := by exact_mod_cast h1
      push_cast at h1R
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) B]
    have hmul : (2 : ℝ) * ((B : ℝ) * ((2 : ℝ) ^ B * (1 + Real.log ((q : ℝ) + 1)) ^ B)) ≤
        (C : ℝ) * (1 + Real.log ((q : ℝ) + 1)) ^ C := by
      calc (2 : ℝ) * ((B : ℝ) * ((2 : ℝ) ^ B * (1 + Real.log ((q : ℝ) + 1)) ^ B))
          = ((2 : ℝ) * (2 : ℝ) ^ B * (B : ℝ)) * (1 + Real.log ((q : ℝ) + 1)) ^ B := by ring
        _ ≤ (C : ℝ) * (1 + Real.log ((q : ℝ) + 1)) ^ C :=
            mul_le_mul hC_ge hpow_BC (pow_nonneg hA_nn B) (Nat.cast_nonneg C)
    linarith
  have hterm2 : (B : ℝ) * ((2 : ℝ) ^ B * (3 + Real.log (1 + Real.log (N : ℝ))) ^ B) ≤ Real.log (N : ℝ) / 2 := by
    have hlt := hU (Real.log (N : ℝ)) hlogN_geU
    have hmul := (div_lt_iff₀ hlogN_pos).mp hlt
    have hB_le : (B : ℝ) ≤ (B : ℝ) + 1 := by linarith
    have hcoeff : (B : ℝ) * (2 : ℝ) ^ B * target ≤ 1 / 2 := by
      dsimp only [target]
      have hden_pos : (0 : ℝ) < 2 * (2 : ℝ) ^ B * ((B : ℝ) + 1) := by positivity
      rw [mul_one_div, div_le_iff₀ hden_pos]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) B]
    have h1 : (B : ℝ) * ((2 : ℝ) ^ B * (3 + Real.log (1 + Real.log (N : ℝ))) ^ B) ≤
        ((B : ℝ) * (2 : ℝ) ^ B * target) * Real.log (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left hmul.le (by positivity : (0 : ℝ) ≤ (B : ℝ) * (2 : ℝ) ^ B)
      linarith
    have h2 : ((B : ℝ) * (2 : ℝ) ^ B * target) * Real.log (N : ℝ) ≤ (1 / 2) * Real.log (N : ℝ) :=
      mul_le_mul_of_nonneg_right hcoeff hlogN_pos.le
    linarith
  have hmul_B := mul_le_mul_of_nonneg_left hpow_split (Nat.cast_nonneg B)
  linarith
