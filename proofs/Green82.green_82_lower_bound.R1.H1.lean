import OMAReductions.R_Green82_green_82_lower_bound_R1

open Filter Real Asymptotics

theorem OMA.solution : OMA.R_Green82_green_82_lower_bound_R1.H1 := by
  intro c hc
  have hx := tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hy := tendsto_log_atTop.comp hx
  refine ⟨fun n : ℕ => (log (log (log (log n))) - log c) / log (log (log n)), (isLittleO_one_iff ℝ).2 ?_, ?_⟩
  · simpa [sub_div] using (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hy).sub (hy.const_div_atTop (log c))
  filter_upwards [hx.eventually (eventually_gt_atTop 1), hy.eventually (eventually_gt_atTop c)] with n h h'
  dsimp at *
  generalize log (log (n : ℝ)) = x at *
  have := hc.trans h'
  rw [abs_of_nonneg (div_nonneg (by simp [log_le_log hc h'.le]) this.le), ← log_div this.ne' hc.ne', ← logb, rpow_sub (by linarith), rpow_one, rpow_logb (by linarith) h.ne' (by positivity)]
  field_simp
  rfl
