import OMAStatements.S_mo_214397

open OMA.S_mo_214397

namespace OMA.P_mo_214397

lemma opnorm_le_frob (n : ℕ) (D : Matrix (Fin n) (Fin n) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) D‖ ≤
      Real.sqrt (∑ i, ∑ j, D i j ^ 2) := by
  have hS : 0 ≤ ∑ i, ∑ j, D i j ^ 2 := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  have key : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) D x‖ ^ 2 ≤
      (∑ i, ∑ j, D i j ^ 2) * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hent : ∀ i, (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) D x) i
        = ∑ j, D i j * x j := by
      intro i
      change (Matrix.mulVec D (WithLp.ofLp x)) i = _
      simp [Matrix.mulVec, dotProduct]
    simp only [hent]
    calc ∑ i, (∑ j, D i j * x j) ^ 2 ≤ ∑ i, (∑ j, D i j ^ 2) * ∑ j, x j ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ i, ∑ j, D i j ^ 2) * ∑ j, x j ^ 2 := by rw [Finset.sum_mul]
  rw [← Real.sqrt_sq (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) D x)),
    ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul hS]
  exact Real.sqrt_le_sqrt key

end OMA.P_mo_214397

theorem OMA.solution : type_of% @OMA.S_mo_214397.main := by
  intro Ω _ μ _ n X hX t ht
  set m : Matrix (Fin n) (Fin n) ℝ := fun i j => ∫ ω, X ω i j ∂μ with hm
  set Y : Ω → ℝ := fun ω => ∑ i, ∑ j, (X ω i j - m i j) ^ 2 with hY
  have hsub : {ω | t ≤ |‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (X ω)‖ -
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) m‖|} ⊆ {ω | t ^ 2 ≤ Y ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have h1 := abs_norm_sub_norm_le (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) (X ω))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) m)
    rw [← map_sub] at h1
    have h2 := OMA.P_mo_214397.opnorm_le_frob n (X ω - m)
    have h3 : t ≤ Real.sqrt (Y ω) := by
      refine hω.trans (h1.trans ?_)
      simpa [hY, Matrix.sub_apply] using h2
    have hYnn : 0 ≤ Y ω := by positivity
    calc t ^ 2 ≤ Real.sqrt (Y ω) ^ 2 := by gcongr
      _ = Y ω := Real.sq_sqrt hYnn
  have hint : ∀ i j, MeasureTheory.Integrable (fun ω => (X ω i j - m i j) ^ 2) μ :=
    fun i j => ((hX i j).sub (MeasureTheory.memLp_const (m i j))).integrable_sq
  have hYint : MeasureTheory.Integrable Y μ := by
    simp only [hY]
    exact MeasureTheory.integrable_finset_sum _ fun i _ =>
      MeasureTheory.integrable_finset_sum _ fun j _ => hint i j
  have hYnn : 0 ≤ᵐ[μ] Y := Filter.Eventually.of_forall fun ω => by
    simp only [hY, Pi.zero_apply]; positivity
  have hmk := MeasureTheory.mul_meas_ge_le_integral_of_nonneg hYnn hYint (t ^ 2)
  have hEY : ∫ ω, Y ω ∂μ = ∑ i, ∑ j, ProbabilityTheory.variance (fun ω => X ω i j) μ := by
    simp only [hY]
    rw [MeasureTheory.integral_finset_sum _ fun i _ =>
      MeasureTheory.integrable_finset_sum _ fun j _ => hint i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_finset_sum _ fun j _ => hint i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ProbabilityTheory.variance_eq_integral (hX i j).aestronglyMeasurable.aemeasurable]
  have ht2 : 0 < t ^ 2 := by positivity
  rw [le_div_iff₀ ht2]
  calc μ.real _ * t ^ 2 ≤ μ.real {ω | t ^ 2 ≤ Y ω} * t ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (MeasureTheory.measureReal_mono hsub (MeasureTheory.measure_ne_top μ _)) ht2.le
    _ = t ^ 2 * μ.real {ω | t ^ 2 ≤ Y ω} := mul_comm _ _
    _ ≤ ∫ ω, Y ω ∂μ := hmk
    _ = _ := hEY
