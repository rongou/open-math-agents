import OMAStatements.S_arxiv_2109_03613

open OMA.S_arxiv_2109_03613

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_03613.main := by
  intro A _ a b u z ha hb ha_eq hb_eq
  have ha_transport : materialDeriv u a z = -(a z + 1) * spatialDiv u z := by
    linear_combination ha_eq
  have hb_transport : materialDeriv u b z = -(b z + 1) * spatialDiv u z := by
    linear_combination hb_eq
  have ha_sq := ((ha.hasFDerivAt.add_const 1).pow 2).const_mul A
  have hb_sq := ((hb.hasFDerivAt.add_const 1).pow 2).const_mul (1 / 2 : ℝ)
  have hpressure := (ha_sq.add hb_sq).sub_const (3 / 2 : ℝ)
  have hcorrection : HasFDerivAt (densityCorrection A a b) _ z :=
    hpressure.sub (ha.hasFDerivAt.const_mul (3 : ℝ))
  unfold materialDeriv at ha_transport hb_transport ⊢
  rw [hcorrection.fderiv]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, Nat.reduceSub, pow_one, two_nsmul]
  rw [ha_transport, hb_transport]
  unfold densityCorrection effectivePressure
  ring
