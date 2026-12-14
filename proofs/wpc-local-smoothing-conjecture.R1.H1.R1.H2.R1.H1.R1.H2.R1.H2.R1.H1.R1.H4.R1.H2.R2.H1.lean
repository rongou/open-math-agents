import OMAReductions.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2

/- Adapted from openai/math@3344da5 (Apache-2.0), cylinder trace comparison. -/

open MeasureTheory intervalIntegral

theorem OMA.solution : OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2.H1 := by
  rintro U f δ γ x₀ q M hγ hm hq hp hi ⟨F, hs, hn, hl, hu⟩
  refine ⟨F, ⟨hs, hn⟩, ?_, (hu x₀).trans (add_le_add_left hi _)⟩
  have hc := hs.continuousOn.comp_continuous hγ hm
  have hcont := continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun t θ => F (γ (t, θ))) hc 0 (2 * Real.pi)
  rw [← intervalIntegral.integral_const_mul]
  refine integral_mono_on (by norm_num) ((continuous_const.mul hq).intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _) fun t ht => ?_
  simpa [Pi.mul_apply, smul_eq_mul] using
    integral_mono (μ := volume) (f := fun _ : ℝ => q t) (by positivity : 0 ≤ 2 * Real.pi) (continuous_const.intervalIntegrable _ _)
      ((hc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      (fun θ => (hp t ht θ).trans (hl _ (hm (t, θ))))
