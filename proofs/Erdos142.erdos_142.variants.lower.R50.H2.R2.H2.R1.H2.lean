import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R50.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R50.H2.R2.H2.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H2 has the same text as hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R50.H2.R2.H2.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos142.erdos_142.variants.lower.R50.H2.R2.H2.R2.H2.lean

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2_H2_R1.H2 := by
  intro C c e hC hc he m
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((m : ℝ) / e) c hc).comp
    (tendsto_rpow_atTop he)
  filter_upwards [h.eventually_lt_const (show (0 : ℝ) < 1 / C by positivity),
    eventually_ge_atTop (0 : ℝ)] with x hx hx₀
  change (x ^ e) ^ ((m : ℝ) / e) * exp (-c * x ^ e) < 1 / C at hx
  rw [← Real.rpow_mul hx₀, show e * ((m : ℝ) / e) = m by field_simp,
    Real.rpow_natCast] at hx
  simpa [mul_assoc, mul_comm, mul_left_comm] using (lt_div_iff₀ hC).mp hx
