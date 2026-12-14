import OMAStatements.S_mo_23404

open MeasureTheory Set OMA.S_mo_23404
open scoped ENNReal BigOperators

namespace OMA.UniformDistance

lemma integrable_uniform {f : ℝ → ℝ} (hf : Continuous f) : Integrable f uniform := by
  unfold uniform
  exact (hf.intervalIntegrable (μ := volume) (-1) 1).1.smul_measure (by simp)

lemma integral_uniform_pow (n : ℕ) :
    (∫ x : ℝ, x ^ n ∂uniform) =
      (2 : ℝ)⁻¹ * ((1 ^ (n + 1) - (-1) ^ (n + 1)) / (n + 1)) := by
  unfold uniform
  rw [integral_smul_measure]
  change (2 : ℝ≥0∞)⁻¹.toReal • (∫ x in Ioc (-1 : ℝ) 1, x ^ n) = _
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
  simp [smul_eq_mul]

lemma integral_of_marginal {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (h : MeasurePreserving X μ uniform) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ w, f (X w) ∂μ) = ∫ x, f x ∂uniform := by
  rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable hf.aestronglyMeasurable).symm

lemma norm_differences_sq {k m : ℕ} (known : Fin k → ℝ) (target u : Fin m → ℝ) :
    ‖differences known target u‖ ^ 2 =
      (∑ i, (known i) ^ 2) + ∑ i, (target i - u i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  rfl

end OMA.UniformDistance

open OMA.UniformDistance

theorem OMA.solution : type_of% @OMA.S_mo_23404.main := by
  intro Ω _ μ _ k m known target U hU
  let D := fun w => differences known target (U w)
  have hu : ∀ i, Integrable (fun w => U w i) μ :=
    fun i => (hU i).integrable_comp_of_integrable (integrable_uniform continuous_id)
  have hu_sq : ∀ i, Integrable (fun w => (U w i) ^ 2) μ :=
    fun i => (hU i).integrable_comp_of_integrable (integrable_uniform (continuous_id.pow 2))
  have hmean : ∀ i, (∫ w, U w i ∂μ) = 0 := by
    intro i
    calc
      (∫ w, U w i ∂μ) = ∫ x : ℝ, x ^ 1 ∂uniform := by
        simpa only [pow_one, id_eq] using integral_of_marginal (hU i) continuous_id
      _ = 0 := by rw [integral_uniform_pow]; norm_num
  have hmoment : ∀ i, (∫ w, (U w i) ^ 2 ∂μ) = (1 : ℝ) / 3 := by
    intro i
    rw [integral_of_marginal (hU i) (f := fun x => x ^ 2) (by fun_prop),
      integral_uniform_pow]
    norm_num
  have hD : Integrable D μ := by
    apply integrable_piLp_iff.mpr
    intro j
    cases j with
    | inl i => exact integrable_const (known i)
    | inr i => exact (integrable_const (target i)).sub (hu i)
  have hDmean : (∫ w, D w ∂μ) = differences known target 0 := by
    apply PiLp.ext
    intro j
    change EuclideanSpace.proj j (∫ w, D w ∂μ) =
      (differences known target 0) j
    rw [← (EuclideanSpace.proj j).integral_comp_comm hD]
    cases j with
    | inl i =>
        change (∫ _ : Ω, known i ∂μ) = known i
        simp
    | inr i =>
        change (∫ w, (target i - U w i) ∂μ) = target i - 0
        rw [integral_sub (integrable_const _) (hu i), hmean i]
        simp
  refine ⟨?_, ?_⟩
  · rw [← hDmean]
    exact norm_integral_le_integral_norm D
  have hshift_int : ∀ i, Integrable (fun w => (target i - U w i) ^ 2) μ :=
    fun i => (hU i).integrable_comp_of_integrable
      (integrable_uniform ((continuous_const.sub continuous_id).pow 2))
  have hshift : ∀ i, (∫ w, (target i - U w i) ^ 2 ∂μ) = (target i) ^ 2 + 1 / 3 := by
    intro i
    have hpoly (w : Ω) : (target i - U w i) ^ 2 =
        (target i ^ 2 - (2 * target i) * U w i) + (U w i) ^ 2 := by ring
    simp_rw [hpoly]
    have hlinear : Integrable (fun w => (2 * target i) * U w i) μ :=
      (hu i).const_mul _
    rw [integral_add ((integrable_const (target i ^ 2)).sub' hlinear) (hu_sq i),
        integral_sub (integrable_const (target i ^ 2)) hlinear,
        integral_const_mul, hmean i, hmoment i]
    simp
  have hsum : Integrable (fun w => ∑ i, (target i - U w i) ^ 2) μ :=
    integrable_finsetSum _ (fun i _ => hshift_int i)
  have hD_sq : Integrable (fun w => ‖D w‖ ^ 2) μ := by
    simpa only [D, norm_differences_sq] using
      (integrable_const (∑ i, (known i) ^ 2)).fun_add hsum
  have hDmoment : (∫ w, ‖D w‖ ^ 2 ∂μ) =
      ‖differences known target 0‖ ^ 2 + (m : ℝ) / 3 := by
    simp_rw [D, norm_differences_sq]
    rw [integral_add (integrable_const _) hsum,
        integral_finsetSum _ (fun i _ => hshift_int i)]
    simp [hshift, Finset.sum_add_distrib, div_eq_mul_inv, add_assoc]
  have hjensen : (∫ w, ‖D w‖ ∂μ) ^ 2 ≤ ∫ w, ‖D w‖ ^ 2 ∂μ :=
    (convexOn_pow 2).map_integral_le (continuous_id.pow 2).continuousOn isClosed_Ici
      (ae_of_all _ fun w => norm_nonneg (D w)) hD.norm hD_sq
  rw [hDmoment] at hjensen
  change (∫ w, ‖D w‖ ∂μ) ≤ _
  have hnonneg : 0 ≤ (∫ w, ‖D w‖ ∂μ) := integral_nonneg fun _ => norm_nonneg _
  have hradicand : 0 ≤ ‖differences known target 0‖ ^ 2 + (m : ℝ) / 3 := by positivity
  exact (sq_le_sq₀ hnonneg (Real.sqrt_nonneg _)).mp
    (by rwa [Real.sq_sqrt hradicand])
