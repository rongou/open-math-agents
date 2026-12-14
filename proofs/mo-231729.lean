import OMAStatements.S_mo_231729

open OMA.S_mo_231729
open MeasureTheory TopologicalSpace Filter
open scoped RealInnerProductSpace Topology

theorem OMA.solution : type_of% @OMA.S_mo_231729.main := by
  classical
  intro X E _ _ _ _ _ _ _ s hs K hK hm hb
  obtain ⟨M, hM⟩ := hb
  have hd : Measurable (fun x => K (x, x)) :=
    hm.comp (measurable_id.prodMk measurable_id)
  have hw₀ : ∀ z ∈ Submodule.span ℝ (Set.range s),
      Measurable (fun x => ⟪z, s x⟫) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, rfl⟩ := hz
      have h : Measurable (fun x : X => K (y, x)) :=
        hm.comp (measurable_const.prodMk measurable_id)
      simpa only [hK] using h
    | zero => simpa using (measurable_const : Measurable (fun _ : X => (0 : ℝ)))
    | add u v hu hv ihu ihv =>
      rw [show (fun x => ⟪u + v, s x⟫) = (fun x => ⟪u, s x⟫) + (fun x => ⟪v, s x⟫) from
        funext (fun x => inner_add_left u v (s x))]
      exact ihu.add ihv
    | smul a u hu ihu =>
      rw [show (fun x => ⟪a • u, s x⟫) = (fun _ : X => a) * (fun x => ⟪u, s x⟫) from
        funext (fun x => real_inner_smul_left u (s x) a)]
      exact measurable_const.mul ihu
  have hw : ∀ z : E, Measurable (fun x => ⟪z, s x⟫) := by
    intro z
    obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (hs z)
    apply measurable_of_tendsto_metrizable (fun n => hw₀ (u n) (hu n))
    rw [tendsto_pi_nhds]
    intro x
    exact (continuous_id.inner continuous_const).continuousAt.tendsto.comp ht
  have hdist : ∀ z : E, Measurable (fun x => dist (s x) z) := by
    intro z
    have hfun : (fun x => dist (s x) z) =
        fun x => Real.sqrt (K (x,x) - 2 * ⟪z, s x⟫ + ‖z‖ ^ 2) := by
      funext x
      rw [dist_eq_norm, hK, real_inner_self_eq_norm_sq, real_inner_comm (s x) z,
        ← norm_sub_sq_real, Real.sqrt_sq (norm_nonneg _)]
    rw [hfun]
    exact ((hd.sub (measurable_const.mul (hw z))).add measurable_const).sqrt
  have hsm : Measurable s := by
    apply measurable_of_isOpen
    intro U hU
    let I := {p : E × ℝ // Metric.ball p.1 p.2 ⊆ U}
    let B : I → Set E := fun p => Metric.ball p.val.1 p.val.2
    have hcover : (⋃ i, B i) = U := by
      apply Set.Subset.antisymm
      · exact Set.iUnion_subset (fun i => i.property)
      · intro x hx
        obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hx
        exact Set.mem_iUnion.mpr ⟨⟨(x,r), hsub⟩, Metric.mem_ball_self hr⟩
    obtain ⟨T, hT, hunion⟩ := isOpen_iUnion_countable B (fun _ => Metric.isOpen_ball)
    rw [← hcover, ← hunion]
    simp only [Set.preimage_iUnion]
    exact MeasurableSet.biUnion hT (fun i _ => measurableSet_lt (hdist i.val.1)
      measurable_const)
  have hnorm : ∀ x, ‖s x‖ ≤ max M 1 := by
    intro x
    have h := (le_abs_self (K (x,x))).trans (hM (x,x))
    rw [hK, real_inner_self_eq_norm_sq] at h
    have h₁ : M ≤ max M 1 := le_max_left _ _
    have h₂ : (1 : ℝ) ≤ max M 1 := le_max_right _ _
    nlinarith [norm_nonneg (s x)]
  have hi (μ : Measure X) [IsFiniteMeasure μ] : Integrable s μ :=
    (integrable_const (max M 1)).mono' hsm.aestronglyMeasurable
      (Eventually.of_forall hnorm)
  have hk (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
      Integrable K (μ.prod ν) :=
    (integrable_const M).mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact hM p)
  have hright (ν : SignedMeasure X) (z : E) :
      signedIntegral ν (fun y => ⟪z, s y⟫) =
        ⟪z, signedIntegral ν s⟫ := by
    unfold signedIntegral
    rw [inner_sub_right, integral_inner (hi _), integral_inner (hi _)]
  have hleft (μ : SignedMeasure X) (z : E) :
      signedIntegral μ (fun x => ⟪s x, z⟫) =
        ⟪signedIntegral μ s, z⟫ := by
    simpa only [real_inner_comm z] using hright μ z
  refine ⟨fun μ => ⟨hi _, hi _⟩, ?_⟩
  intro μ ν
  have heq : (fun x => signedIntegral ν (fun y => K (x,y))) =
      fun x => ⟪s x, signedIntegral ν s⟫ := by
    funext x
    simp only [hK]
    exact hright ν (s x)
  constructor
  · rw [heq, hleft]
  · unfold signedIntegral signedProductIntegral
    rw [integral_sub (hk _ _).integral_prod_left (hk _ _).integral_prod_left,
      integral_sub (hk _ _).integral_prod_left (hk _ _).integral_prod_left]
    simp only [integral_prod K (hk _ _)]
