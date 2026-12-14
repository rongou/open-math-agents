import OMAStatements.S_mo_154874

open OMA.S_mo_154874

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction NNReal

namespace OMA.P_mo_154874

lemma weight_nonneg (x : ℝ) : 0 ≤ weight x := by
  unfold weight; positivity

lemma weight_integrable (μ : P₁) : Integrable weight (μ.val : Measure ℝ) := by
  unfold weight
  exact (integrable_const 1).add μ.2

noncomputable def phi (μ : P₁) : FiniteMeasure ℝ :=
  ⟨(μ.val : Measure ℝ).withDensity (fun x => ENNReal.ofReal (weight x)),
    isFiniteMeasure_withDensity_ofReal (weight_integrable μ).2⟩

lemma weight_meas : Measurable (fun x => Real.toNNReal (weight x)) := by
  unfold weight
  exact (continuous_const.add continuous_abs).measurable.real_toNNReal

lemma int_phi (μ : P₁) (f : ℝ →ᵇ ℝ) :
    ∫ x, f x ∂(phi μ : Measure ℝ) = test f μ := by
  show ∫ x, f x ∂((μ.val : Measure ℝ).withDensity
      (fun x => ((Real.toNNReal (weight x) : ℝ≥0) : ENNReal))) = _
  rw [integral_withDensity_eq_integral_smul weight_meas]
  unfold test
  congr 1
  ext x
  rw [NNReal.smul_def, Real.coe_toNNReal _ (weight_nonneg x), smul_eq_mul]

lemma phi_ne_zero (μ : P₁) : phi μ ≠ 0 := by
  intro h
  have h0 := int_phi μ (BoundedContinuousFunction.const ℝ 1)
  rw [h] at h0
  simp only [FiniteMeasure.toMeasure_zero, integral_zero_measure] at h0
  have hc : Integrable (fun _ : ℝ => (1:ℝ)) (μ.val : Measure ℝ) := integrable_const 1
  have hs : test (BoundedContinuousFunction.const ℝ 1) μ
      = ∫ x, (1:ℝ) ∂(μ.val : Measure ℝ) + ∫ x, |x| ∂(μ.val : Measure ℝ) := by
    rw [← integral_add hc μ.2]
    simp [test, weight]
  have h2 : 0 ≤ ∫ x, |x| ∂(μ.val : Measure ℝ) := integral_nonneg (fun x => abs_nonneg x)
  have h3 : ∫ x, (1:ℝ) ∂(μ.val : Measure ℝ) = 1 := by simp
  linarith

noncomputable def theta (μ : P₁) : ℝ≥0 × ProbabilityMeasure ℝ :=
  ((phi μ).mass, (phi μ).normalize)

lemma key {γ : Type*} (F : Filter γ) (h : γ → P₁) (μ : P₁) :
    Tendsto h F (@nhds _ momentTopology μ) ↔
      ∀ g : ℝ →ᵇ ℝ, Tendsto (fun i => test g (h i)) F (𝓝 (test g μ)) := by
  unfold momentTopology
  rw [nhds_iInf, tendsto_iInf]
  refine forall_congr' fun g => ?_
  rw [nhds_induced, tendsto_comap_iff]
  rfl

lemma key2 {γ : Type*} (F : Filter γ) (h : γ → P₁) (μ : P₁) :
    Tendsto h F (@nhds _ momentTopology μ) ↔
      Tendsto (fun i => theta (h i)) F (𝓝 (theta μ)) := by
  rw [key, nhds_prod_eq, tendsto_prod_iff']
  simp only [theta]
  rw [and_comm, FiniteMeasure.tendsto_normalize_iff_tendsto (phi_ne_zero μ),
    FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  simp only [int_phi]

lemma nhds_eq (μ : P₁) :
    @nhds P₁ momentTopology μ = comap theta (𝓝 (theta μ)) :=
  le_antisymm (tendsto_iff_comap.1 ((key2 _ id μ).1 tendsto_id))
    ((key2 _ id μ).2 tendsto_comap)

lemma fc : @FirstCountableTopology P₁ momentTopology :=
  @FirstCountableTopology.mk P₁ momentTopology (fun μ => by
    rw [nhds_eq]
    infer_instance)

end OMA.P_mo_154874

open OMA.P_mo_154874 in
theorem OMA.solution : type_of% @OMA.S_mo_154874.main :=
  ⟨fc, fun μs μ => key atTop μs μ⟩
