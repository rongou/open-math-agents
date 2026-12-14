import OMAStatements.S_mo_455380

open Filter OMA.S_mo_455380
open scoped ContDiff Topology

theorem OMA.solution : type_of% @OMA.S_mo_455380.main := by
  let right (x : ℝ) : ℂ := expNegInvGlue x
  let left (x : ℝ) : ℂ := expNegInvGlue (-x)
  let f (x : ℝ) : ℂ := right x + left x
  let g (x : ℝ) : ℂ := right x - left x
  have hright : ContDiff ℝ ∞ right :=
    Complex.ofRealCLM.contDiff.comp expNegInvGlue.contDiff
  have hleft : ContDiff ℝ ∞ left :=
    hright.comp contDiff_id.neg
  refine ⟨f, g, hright.add hleft, hright.sub hleft, ?_, ?_, ?_, ?_⟩
  · simp [f, right, left]
  · simp [g, right, left]
  · funext x
    apply Quotient.sound
    change f x = g x ∨ f x = -(g x)
    rcases le_total 0 x with hx | hx
    · left
      simp [f, g, left, expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr hx)]
    · right
      simp [f, g, right, expNegInvGlue.zero_of_nonpos hx]
  · rintro (heq | heq)
    · obtain ⟨x, hx, hfg⟩ := heq.exists_lt
      have hpos := expNegInvGlue.pos_of_pos (neg_pos.mpr hx)
      have hre := congrArg Complex.re hfg
      simp [f, g, right, left, expNegInvGlue.zero_of_nonpos hx.le] at hre
      linarith
    · obtain ⟨x, hx, hfg⟩ := heq.exists_gt
      have hpos := expNegInvGlue.pos_of_pos hx
      have hre := congrArg Complex.re hfg
      simp [f, g, right, left, expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr hx.le)] at hre
      linarith
