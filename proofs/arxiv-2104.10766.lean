import OMAStatements.S_arxiv_2104_10766

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_10766.main := by
  intro A _ a b _ z hz
  by_contra h
  push Not at h
  have hzb : z ∉ spectrum ℂ b := fun hm => by
    rw [Metric.infDist_zero_of_mem hm] at h
    linarith [norm_nonneg (a - b)]
  set r := Metric.infDist z (spectrum ℂ b)
  have hd : 0 < r := lt_of_le_of_lt (norm_nonneg _) h
  set f : ℂ → ℂ := fun w => (z - w)⁻¹ with hf
  have hne : ∀ w ∈ spectrum ℂ b, z - w ≠ 0 := fun w hw h0 => hzb (by
    rwa [sub_eq_zero.mp h0])
  have hfc : ContinuousOn f (spectrum ℂ b) :=
    (continuousOn_const.sub continuousOn_id).inv₀ hne
  set c := cfc f b
  have hcn : ‖c‖ ≤ r⁻¹ := by
    refine norm_cfc_le (inv_nonneg.mpr hd.le) fun w hw => ?_
    rw [hf, norm_inv]
    gcongr
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hw
  have hzbc : (algebraMap ℂ A z - b) * c = 1 := by
    have e1 : cfc (fun w : ℂ => z - w) b = algebraMap ℂ A z - b := by
      rw [cfc_sub (fun _ => z) (fun w => w), cfc_const z b, cfc_id' ℂ b]
    rw [← e1, ← cfc_mul _ _ _ (by fun_prop) hfc, ← cfc_const_one ℂ b]
    refine cfc_congr fun w hw => ?_
    simp [hf, mul_inv_cancel₀ (hne w hw)]
  have hlt : ‖c * (a - b)‖ < 1 := by
    calc ‖c * (a - b)‖ ≤ ‖c‖ * ‖a - b‖ := norm_mul_le _ _
      _ < 1 := by
        rcases (norm_nonneg c).eq_or_lt with h0 | h0
        · rw [← h0]; simp
        calc ‖c‖ * ‖a - b‖ < ‖c‖ * r := by gcongr
          _ ≤ r⁻¹ * r := by gcongr
          _ = 1 := inv_mul_cancel₀ hd.ne'
  have hu : IsUnit (algebraMap ℂ A z - b) := spectrum.notMem_iff.mp hzb
  have key : algebraMap ℂ A z - a = (algebraMap ℂ A z - b) * (1 - c * (a - b)) := by
    rw [mul_sub, mul_one, ← mul_assoc, hzbc, one_mul]; abel
  apply spectrum.mem_iff.mp hz
  rw [key]
  exact hu.mul (Units.oneSub (c * (a - b)) hlt).isUnit
