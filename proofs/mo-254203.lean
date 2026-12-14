import OMAStatements.S_mo_254203

open OMA.S_mo_254203

theorem OMA.solution : type_of% @OMA.S_mo_254203.main := by
  let f : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨f.normed MeasureTheory.volume, fun _ => (1 : ℝ), f.contDiff_normed,
    f.hasCompactSupport_normed, f.support_normed_eq, f.nonneg_normed, f.integral_normed,
    contDiff_const, MeasureTheory.memLp_top_const _, ?_, isCompact_Icc, ?_, ?_⟩
  · simp only [deriv_const']
    exact MeasureTheory.memLp_top_const _
  · intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rintro ⟨C, hC, δ, hδ, h⟩
    have hm : 0 < min δ 1 := lt_min hδ one_pos
    have he0 : 0 < min δ 1 / 2 := by positivity
    have heδ : min δ 1 / 2 < δ := by linarith [min_le_left δ 1]
    have he1 : min δ 1 / 2 < 1 := by linarith [min_le_right δ 1]
    have H := h (min δ 1 / 2) he0 heδ
    have hzero : ∀ x ∈ Set.Icc (1 : ℝ) 2,
        (fun x => (fun _ : ℝ => (1 : ℝ)) x - printedMollification (fun _ => 1)
          (f.normed MeasureTheory.volume) (min δ 1 / 2) x) x = (fun _ : ℝ => (1 : ℝ)) x := by
      intro x hx
      have hr : f.normed MeasureTheory.volume (x / (min δ 1 / 2)) = 0 := by
        rw [← Function.notMem_support, f.support_normed_eq]
        show ¬ x / (min δ 1 / 2) ∈ Metric.ball (0 : ℝ) 1
        have h1 : 1 < x / (min δ 1 / 2) := (one_lt_div he0).mpr (by linarith [hx.1])
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
        linarith
      simp [printedMollification, hr]
    rw [deriv_const', MeasureTheory.eLpNorm_zero', mul_zero, nonpos_iff_eq_zero,
      MeasureTheory.eLpNorm_congr_ae
        (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc hzero)] at H
    have hμ : MeasureTheory.volume.restrict (Set.Icc (1 : ℝ) 2) ≠ 0 := by
      rw [Ne, MeasureTheory.Measure.restrict_eq_zero, Real.volume_Icc]
      norm_num
    rw [MeasureTheory.eLpNorm_const _ (by simp) hμ] at H
    simp at H
