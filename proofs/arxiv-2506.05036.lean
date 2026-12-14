import OMAStatements.S_arxiv_2506_05036

open OMA.S_arxiv_2506_05036
open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_05036.main := by
  intro Θ h0 hpi
  have ha : 0 < Real.tan (Θ / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
  have hcd : ContDiff ℝ 1 (equalRadiusAngle Θ) := by
    unfold equalRadiusAngle
    exact Real.contDiff_arctan.comp
      (contDiff_const.div Real.contDiff_cosh (fun x => (Real.cosh_pos x).ne'))
  have hc : Continuous (equalRadiusAngle Θ) := hcd.continuous
  refine ⟨hcd.contDiffOn, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    unfold equalRadiusAngle
    apply Real.arctan_strictMono
    have h1 : Real.cosh x < Real.cosh y :=
      Real.cosh_strictMonoOn (Set.mem_Ici.2 (le_of_lt hx)) (Set.mem_Ici.2 (le_of_lt hy)) hxy
    exact div_lt_div_of_pos_left ha (Real.cosh_pos x) h1
  · have h00 : equalRadiusAngle Θ 0 = Θ / 2 := by
      unfold equalRadiusAngle
      rw [Real.cosh_zero, div_one]
      exact Real.arctan_tan (by linarith) (by linarith)
    have := hc.tendsto 0
    rw [h00] at this
    exact this.mono_left nhdsWithin_le_nhds
  · have hcosh : Tendsto Real.cosh atTop atTop := by
      have he : Tendsto (fun x => Real.exp x / 2) atTop atTop :=
        Real.tendsto_exp_atTop.atTop_div_const two_pos
      refine tendsto_atTop_mono (fun x => ?_) he
      rw [Real.cosh_eq]
      have := Real.exp_pos (-x)
      linarith
    have hq : Tendsto (fun t => Real.tan (Θ / 2) / Real.cosh t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hcosh
    have := (Real.continuous_arctan.tendsto 0).comp hq
    rw [Real.arctan_zero] at this
    exact this
