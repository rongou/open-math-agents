import OMAStatements.S_arxiv_2503_19734
import Mathlib

open MeasureTheory Metric Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2503_19734.main := by
  intro k hk f hf
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  constructor
  · intro A hA
    simp only [OMA.S_arxiv_2503_19734.surface]
    rw [Measure.toSphere_apply' _ hA, hdim]
  · simp only [OMA.S_arxiv_2503_19734.surface]
    set μ := (volume : Measure (EuclideanSpace ℝ (Fin k))) with hμ
    have e := μ.measurePreserving_homeomorphUnitSphereProd
    have hmeas : Measurable fun y : sphere (0 : EuclideanSpace ℝ (Fin k)) 1 × Ioi (0 : ℝ) =>
        f ((homeomorphUnitSphereProd _).symm y : EuclideanSpace ℝ (Fin k)) :=
      hf.comp (continuous_subtype_val.comp (homeomorphUnitSphereProd _).symm.continuous).measurable
    have h1 := e.lintegral_comp_emb (Homeomorph.measurableEmbedding _)
      (fun y => f ((homeomorphUnitSphereProd _).symm y : EuclideanSpace ℝ (Fin k)))
    simp only [Homeomorph.symm_apply_apply] at h1
    have hG : Measurable fun r : Ioi (0 : ℝ) =>
        ∫⁻ u, f ((r : ℝ) • (u : EuclideanSpace ℝ (Fin k))) ∂μ.toSphere := by
      have : Measurable fun z : Ioi (0 : ℝ) × sphere (0 : EuclideanSpace ℝ (Fin k)) 1 =>
          f ((z.1 : ℝ) • (z.2 : EuclideanSpace ℝ (Fin k))) := by
        apply hf.comp
        exact (continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd) |>.measurable
      exact this.lintegral_prod_right'
    calc ∫⁻ x, f x ∂μ
        = ∫⁻ x : ({(0 : EuclideanSpace ℝ (Fin k))}ᶜ : Set _), f x ∂(μ.comap (↑)) := by
          rw [lintegral_subtype_comap (measurableSet_singleton _).compl,
            restrict_compl_singleton]
      _ = ∫⁻ y, f ((homeomorphUnitSphereProd _).symm y : EuclideanSpace ℝ (Fin k))
            ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ
              (EuclideanSpace ℝ (Fin k)) - 1))) := h1
      _ = ∫⁻ r, ∫⁻ u, f ((r : ℝ) • (u : EuclideanSpace ℝ (Fin k))) ∂μ.toSphere
            ∂(Measure.volumeIoiPow (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) - 1)) := by
          rw [lintegral_prod_symm' _ hmeas]
          rfl
      _ = ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal ((r : ℝ) ^ (k - 1)) *
            ∫⁻ u, f ((r : ℝ) • (u : EuclideanSpace ℝ (Fin k))) ∂μ.toSphere
            ∂(volume.comap Subtype.val) := by
          rw [hdim, Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul₀
            (by fun_prop) hG.aemeasurable]
          rfl
      _ = _ := lintegral_subtype_comap measurableSet_Ioi
            (fun r => ENNReal.ofReal (r ^ (k - 1)) *
              ∫⁻ u, f (r • (u : EuclideanSpace ℝ (Fin k))) ∂μ.toSphere)
