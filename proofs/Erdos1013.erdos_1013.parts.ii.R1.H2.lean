import OMAReductions.R_Erdos1013_erdos_1013_parts_ii_R1

/-!
# Step H2 of the reduction Erdos1013.erdos_1013.parts.ii.R1

Shorter proof (the first solve keeps its credit). For `k > 1` the ratio is
`(1 + 1/k)^2 * (1 + (log (k+1) - log k) / log k)`, and `log (k+1) - log k → 0` while `log k → ∞`.
-/

open Filter Topology in
theorem OMA.solution : OMA.R_Erdos1013_erdos_1013_parts_ii_R1.H2 := by
  intro c hc
  have h := (((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat).pow 2).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).add (Real.tendsto_log_nat_add_one_sub_log.div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))
  simp at h
  refine h.congr' ((eventually_gt_atTop 1).mono fun k hk => ?_)
  have : Real.log k ≠ 0 := (Real.log_pos (by exact_mod_cast hk)).ne'
  have : (k : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring
