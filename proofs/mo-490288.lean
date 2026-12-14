import OMAStatements.S_mo_490288

open OMA.S_mo_490288
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ENNReal NNReal

namespace OMA.P_mo_490288

theorem key {X : Type*} [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → Measure X) (w : C(X, ℝ)) (hw : ∀ x, 0 < w x)
    (hν : ∀ n, IsProbabilityMeasure ((μ n).withDensity (fun x => ENNReal.ofReal (w x))))
    (ht : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ n, (μ n).withDensity (fun x => ENNReal.ofReal (w x)) Kᶜ ≤ ε) :
    ∃ (ρ : Measure X) (φ : ℕ → ℕ), SigmaFinite ρ ∧ StrictMono φ ∧
      ∀ f : C(X, ℝ),
        (HasCompactSupport f ∨ ∃ C : ℝ, ∀ x, ‖f x / w x‖ ≤ C) →
        Tendsto (fun n => ∫ x, f x ∂μ (φ n)) atTop (𝓝 (∫ x, f x ∂ρ)) := by
  let ν : ℕ → ProbabilityMeasure X := fun n => ⟨_, hν n⟩
  have hS : IsTightMeasureSet {((P : ProbabilityMeasure X) : Measure X) | P ∈ range ν} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K, hK, hK'⟩ := ht ε hε
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact hK' n
  have hc := isCompact_closure_of_isTightMeasureSet hS
  obtain ⟨P, -, φ, hφ, hlim⟩ := hc.tendsto_subseq (x := ν) (fun n => subset_closure ⟨n, rfl⟩)
  refine ⟨(P : Measure X).withDensity (fun x => ENNReal.ofReal ((w x)⁻¹)), φ, inferInstance,
    hφ, ?_⟩
  intro f hf
  have hfw : Continuous (fun x => f x / w x) :=
    f.continuous.div w.continuous (fun x => (hw x).ne')
  have hb : ∃ C : ℝ, ∀ x, ‖f x / w x‖ ≤ C := by
    rcases hf with hf | hf
    · have hcs : HasCompactSupport (fun x => f x / w x) := by
        have := hf.mul_right (f' := fun x => (w x)⁻¹)
        simp only [div_eq_mul_inv]
        exact this
      exact hfw.bounded_above_of_compact_support hcs
    · exact hf
  obtain ⟨C, hC⟩ := hb
  let g : BoundedContinuousFunction X ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x => f x / w x) hfw C hC
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) g
  have e1 : ∀ n, ∫ x, f x ∂μ n = ∫ x, g x ∂(ν n : Measure X) := by
    intro n
    change _ = ∫ x, f x / w x ∂((μ n).withDensity (fun x => ENNReal.ofReal (w x)))
    have : (fun x => ENNReal.ofReal (w x)) =
        fun x => ((Real.toNNReal (w x) : ℝ≥0) : ℝ≥0∞) := rfl
    rw [this, integral_withDensity_eq_integral_smul (f := fun x => Real.toNNReal (w x))
      (continuous_real_toNNReal.comp w.continuous).measurable]
    congr 1; ext x
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hw x).le, smul_eq_mul,
      mul_div_cancel₀ _ (hw x).ne']
  have e2 : ∫ x, f x ∂((P : Measure X).withDensity (fun x => ENNReal.ofReal ((w x)⁻¹))) =
      ∫ x, g x ∂(P : Measure X) := by
    have : (fun x => ENNReal.ofReal ((w x)⁻¹)) =
        fun x => ((Real.toNNReal ((w x)⁻¹) : ℝ≥0) : ℝ≥0∞) := rfl
    rw [this, integral_withDensity_eq_integral_smul (f := fun x => Real.toNNReal ((w x)⁻¹))
      (continuous_real_toNNReal.comp (w.continuous.inv₀ fun x => (hw x).ne')).measurable]
    congr 1; ext x
    rw [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.2 (hw x).le), smul_eq_mul]
    change _ = f x / w x
    rw [div_eq_inv_mul]
  rw [e2]
  exact h1.congr (fun n => (e1 (φ n)).symm)

end OMA.P_mo_490288

theorem OMA.solution : type_of% @OMA.S_mo_490288.main := by
  intro d
  letI : MeasurableSpace (Path d) := borel (Path d)
  have : BorelSpace (Path d) := ⟨rfl⟩
  intro μ w hw ν hν ht
  exact OMA.P_mo_490288.key μ w hw hν ht
