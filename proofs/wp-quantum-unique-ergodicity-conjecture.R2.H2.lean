import OMAReductions.R_wp_quantum_unique_ergodicity_conjecture_R2

namespace A5QUE

open MeasureTheory Filter Topology

theorem subseq (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M] (ν : Measure M) [IsProbabilityMeasure ν]
    (g : ℕ → M → ℝ) (hc : ∀ k, Continuous (g k)) (h0 : ∀ k x, 0 ≤ g k x)
    (h1 : ∀ k, ∫ x, g k x ∂ν = 1) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ m : Measure M, IsProbabilityMeasure m ∧
      ∀ a : M → ℝ, Continuous a →
        Tendsto (fun k => ∫ x, a x * g (ψ k) x ∂ν) atTop (nhds (∫ x, a x ∂m)) := by
  have hint : ∀ k, Integrable (g k) ν := fun k =>
    (BoundedContinuousFunction.mkOfCompact ⟨g k, hc k⟩).integrable ν
  have hmeas : ∀ k, Measurable (fun x => ENNReal.ofReal (g k x)) := fun k =>
    (hc k).measurable.ennreal_ofReal
  have hprob : ∀ k, IsProbabilityMeasure (ν.withDensity (fun x => ENNReal.ofReal (g k x))) := by
    intro k
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hint k) (Eventually.of_forall (h0 k)), h1 k,
      ENNReal.ofReal_one]
  let μs : ℕ → ProbabilityMeasure M := fun k =>
    ⟨ν.withDensity (fun x => ENNReal.ofReal (g k x)), hprob k⟩
  obtain ⟨μ, ψ, hψ, hlim⟩ := CompactSpace.tendsto_subseq μs
  refine ⟨ψ, hψ, (μ : Measure M), inferInstance, fun a ha => ?_⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hlim
  have hl := hlim (BoundedContinuousFunction.mkOfCompact ⟨a, ha⟩)
  have heq : ∀ k, ∫ x, a x * g (ψ k) x ∂ν =
      ∫ ω, (BoundedContinuousFunction.mkOfCompact ⟨a, ha⟩) ω ∂((μs ∘ ψ) k : Measure M) := by
    intro k
    show ∫ x, a x * g (ψ k) x ∂ν =
      ∫ ω, a ω ∂(ν.withDensity (fun x => ENNReal.ofReal (g (ψ k) x)))
    rw [integral_withDensity_eq_integral_toReal_smul (hmeas (ψ k))
      (Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
    refine integral_congr_ae (Eventually.of_forall (fun x => ?_))
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (h0 (ψ k) x)]
    ring
  simp only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] at hl
  refine (tendsto_congr heq).mpr ?_
  simpa only [BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk] using hl

end A5QUE

theorem OMA.solution : OMA.R_wp_quantum_unique_ergodicity_conjecture_R2.H2 := by
  intro M _ _ _ _ _ _ ν _ g hc h0 h1
  exact A5QUE.subseq M ν g hc h0 h1
