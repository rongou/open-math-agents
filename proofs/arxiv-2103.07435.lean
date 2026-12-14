import OMAStatements.S_arxiv_2103_07435

open OMA.S_arxiv_2103_07435
open Filter
open scoped InnerProductSpace Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_07435.main := by
  intro H _ _ _ e he P hP hweak f
  let r := f - ⟪e, f⟫_ℝ • e
  have hr : ⟪e, r⟫_ℝ = 0 := by
    simp [r, inner_sub_right, real_inner_smul_right, he]
  have hs : Tendsto (fun j => ‖P j r‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
      hr, zero_smul, inner_zero_right] using hweak r r
  have hn : Tendsto (fun j => ‖P j r‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hs)
  have hz : Tendsto (fun j => P j r) atTop (𝓝 (0 : H)) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hn
  simpa [r, map_sub, map_smul, hP] using
    hz.add (tendsto_const_nhds (x := ⟪e, f⟫_ℝ • e))
