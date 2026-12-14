import OMAStatements.S_mo_474658

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal
open OMA.S_mo_474658

theorem OMA.solution : type_of% @OMA.S_mo_474658.main := by
  intro i1 i2 i3 i4 hm μ₀ K
  letI : MeasurableSpace (ProbabilityMeasure Paths) := borel _
  refine ⟨fun n => measurable_const, ae_of_all _ (fun s => tendsto_const_nhds), ?_⟩
  rintro ⟨Ω, m, Q, hQ, Y, B, Kstar, hY, hB, hKm, hKlaw, hconv⟩
  haveI : BorelSpace (ProbabilityMeasure Paths) := ⟨rfl⟩
  have hs : IsProbabilityMeasure sampleLaw := by unfold sampleLaw; infer_instance
  have h1 : ∀ n, ∀ᵐ ω ∂Q, Kstar n (fun i => Y ω i.val) = μ₀ := by
    intro n
    have hl := hKlaw n
    apply ae_of_ae_map hl.aemeasurable (p := fun y => y = μ₀)
    rw [hl.map_eq, Measure.map_const, measure_univ, one_smul, ae_dirac_eq]
    exact rfl
  have h2 : ∀ k : ℕ, ∀ᵐ ω ∂Q,
      (μ₀ : Measure Paths) {f | (1 / ((k : ℝ) + 1)) < dist f (B ω)} = 0 := by
    intro k
    filter_upwards [ae_all_iff.2 h1, hconv (1 / ((k : ℝ) + 1)) (by positivity)] with ω h1ω hω
    simp only [h1ω] at hω
    exact tendsto_nhds_unique tendsto_const_nhds hω
  obtain ⟨ω, hω⟩ := (ae_all_iff.2 h2).exists
  have hcompl : (μ₀ : Measure Paths) {B ω}ᶜ = 0 := by
    have : ({B ω}ᶜ : Set Paths) = ⋃ k : ℕ, {f | 1 / ((k : ℝ) + 1) < dist f (B ω)} := by
      ext f
      simp only [mem_compl_iff, mem_singleton_iff, mem_iUnion, mem_ofPred_eq]
      constructor
      · intro hf
        exact exists_nat_one_div_lt (dist_pos.2 hf)
      · rintro ⟨k, hk⟩ rfl
        rw [dist_self] at hk
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
    rw [this]
    exact measure_iUnion_null hω
  have hsing : (μ₀ : Measure Paths) {B ω} = 0 := by
    have hv : (1 / 4 : ℝ≥0) ≠ 0 := by norm_num
    have := nullSingletonClass_gaussianReal (μ := 0) hv
    have heq : (μ₀ : Measure Paths) = (gaussianReal 0 (1 / 4)).map bridgePath :=
      ProbabilityMeasure.toMeasure_map _ _
    rw [heq, Measure.map_apply hm (measurableSet_singleton _)]
    apply Set.Subsingleton.measure_zero
    intro z hz z' hz'
    simp only [mem_preimage, mem_singleton_iff] at hz hz'
    have := congrArg (fun p : Paths => p.1 0) (hz.trans hz'.symm)
    simpa [bridgePath] using this
  have := measure_union_null hsing hcompl
  rw [union_compl_self, measure_univ] at this
  exact one_ne_zero this
