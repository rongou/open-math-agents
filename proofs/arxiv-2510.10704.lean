import OMAStatements.S_arxiv_2510_10704

open OMA.S_arxiv_2510_10704

open Filter MeasureTheory Metric Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_10704.main := by
  intro d u v ρ x₀ hu hv _ hρ hsupp _ _ ℓ hℓ
  have hρc : Continuous ρ := hρ.continuous
  have hcs : HasCompactSupport ρ := by
    refine HasCompactSupport.of_support_subset_isCompact (K := closedBall 0 1)
      (isCompact_closedBall 0 1) ?_
    exact (subset_tsupport ρ).trans (hsupp.trans ball_subset_closedBall)
  obtain ⟨C, hC⟩ := hρc.bounded_above_of_compact_support hcs
  have hg : Integrable (fun w : Space d => u (x₀ - ℓ • w)) :=
    (hu.comp_sub_left x₀).comp_smul hℓ.ne'
  have h1 : Integrable (fun w : Space d => ρ w * u (x₀ - ℓ • w)) :=
    hg.bdd_mul hρc.aestronglyMeasurable (Eventually.of_forall hC)
  have h2 : IntegrableOn (fun w : Space d => ρ w * v w) (ball 0 1) :=
    Integrable.bdd_mul hv hρc.aestronglyMeasurable.restrict (Eventually.of_forall hC)
  have hz : ∀ w, w ∉ ball (0 : Space d) 1 → ρ w = 0 := fun w hw =>
    image_eq_zero_of_notMem_tsupport (fun h => hw (hsupp h))
  have hmol : mollified u ρ ℓ x₀ = ∫ w in ball 0 1, ρ w * u (x₀ - ℓ • w) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => by simp [hz w hw])]
    unfold mollified
    rw [integral_const_mul]
    have := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Space d)))
      (fun z : Space d => u (x₀ - z) * ρ (ℓ⁻¹ • z)) ℓ (hR := hℓ.le)
    simp only [finrank_euclideanSpace_fin, smul_eq_mul] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [smul_smul, inv_mul_cancel₀ hℓ.ne', one_smul, mul_comm]
  rw [hmol, ← integral_sub h1.integrableOn h2]
  refine abs_integral_le_integral_abs.trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  beta_reduce
  rw [← mul_sub, abs_mul, mul_comm]
