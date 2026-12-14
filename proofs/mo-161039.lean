import OMAStatements.S_mo_161039

open OMA.S_mo_161039
open MeasureTheory Set Metric
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_161039.main := by
  intro d μ v hv h hh
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let m : Measure E := volume
  have hg : Measurable (gaussianDensity μ v) := by
    unfold gaussianDensity
    fun_prop
  have hn : Measurable (fun x : E => h (‖x‖⁻¹ • x)) :=
    hh.comp (measurable_norm.inv.smul measurable_id)
  rw [lintegral_withDensity_eq_lintegral_mul _ hg hn]
  let F : sphere (0 : E) 1 × Ioi (0 : ℝ) → ℝ≥0∞ :=
    fun p => gaussianDensity μ v (p.2.val • p.1.val) * h p.1.val
  have hF : Measurable F := by
    exact (hg.comp (measurable_subtype_coe.comp measurable_snd |>.smul
      (measurable_subtype_coe.comp measurable_fst))).mul
      (hh.comp (measurable_subtype_coe.comp measurable_fst))
  have hdim : Module.finrank ℝ E - 1 = d := by
    simp [E, finrank_euclideanSpace_fin]
  have hp := m.measurePreserving_homeomorphUnitSphereProd
  rw [hdim] at hp
  calc
    _ = ∫⁻ x : ({0}ᶜ : Set E), (gaussianDensity μ v x.val) *
        h (‖x.val‖⁻¹ • x.val) ∂(m.comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl
        (fun x : E => gaussianDensity μ v x * h (‖x‖⁻¹ • x)), restrict_compl_singleton]
      rfl
    _ = ∫⁻ p, F p ∂(m.toSphere.prod (Measure.volumeIoiPow d)) := by
      rw [← hp.lintegral_comp hF]
      apply lintegral_congr
      intro x
      have hx : ‖x.val‖ ≠ 0 := by
        exact norm_ne_zero_iff.mpr (fun he => x.property (by simp [he]))
      simp [F, homeomorphUnitSphereProd_apply_fst_coe,
        homeomorphUnitSphereProd_apply_snd_coe, smul_smul, hx]
    _ = _ := by
      rw [lintegral_prod F hF.aemeasurable]
      apply lintegral_congr
      intro u
      have hrad : Measurable (fun r : ℝ => gaussianDensity μ v (r • u.val)) :=
        hg.comp (measurable_id.smul measurable_const)
      have hpow : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ d)) :=
        (measurable_id.pow_const d).ennreal_ofReal
      change (∫⁻ r : Ioi (0 : ℝ), gaussianDensity μ v (r.val • u.val) * h u.val
        ∂Measure.volumeIoiPow d) = _
      have h1 : Measurable (fun r : Ioi (0 : ℝ) => ENNReal.ofReal (r.val ^ d)) :=
        hpow.comp measurable_subtype_coe
      have h2 : Measurable (fun r : Ioi (0 : ℝ) => gaussianDensity μ v (r.val • u.val) * h u.val) :=
        (hrad.comp measurable_subtype_coe).mul measurable_const
      rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ h1 h2]
      change (∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (r.val ^ d) *
        (gaussianDensity μ v (r.val • u.val) * h u.val) ∂(volume.comap Subtype.val)) = _
      rw [lintegral_subtype_comap measurableSet_Ioi
        (fun r : ℝ => ENNReal.ofReal (r ^ d) * (gaussianDensity μ v (r • u.val) * h u.val))]
      have h3 : Measurable (fun r : ℝ => gaussianDensity μ v (r • u.val) * ENNReal.ofReal (r ^ d)) :=
        hrad.mul hpow
      rw [← lintegral_const_mul _ h3]
      apply lintegral_congr
      intro r
      ac_rfl
