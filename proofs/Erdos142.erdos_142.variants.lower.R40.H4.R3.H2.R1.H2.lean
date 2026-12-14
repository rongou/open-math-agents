import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R40.H4.R3.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R40.H4.R3.H2.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H2 has the same text as hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R40.H4.R3.H2.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos142.erdos_142.variants.lower.R40.H4.R3.H2.R2.H2.lean

/-! A stretched exponential eventually dominates every constant multiple of the square. -/

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R1.H2 := by
  intro b C hb _
  have h := (tendsto_exp_div_rpow_atTop (2 / b)).comp
    ((tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop)
  filter_upwards [h.eventually_gt_atTop C, eventually_gt_atTop (0 : ℕ)] with j hj hpos
  change C < Real.exp ((j : ℝ) ^ b) / ((j : ℝ) ^ b) ^ (2 / b) at hj
  rw [← Real.rpow_mul (by positivity), show b * (2 / b) = 2 by field_simp [hb.ne'],
    Real.rpow_two] at hj
  exact (lt_div_iff₀ (by positivity)).mp hj
