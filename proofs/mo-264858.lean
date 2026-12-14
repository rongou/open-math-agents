import OMAStatements.S_mo_264858

open OMA.S_mo_264858 MeasureTheory Set Filter
open scoped BigOperators

private theorem average_partition {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {n : ℕ} {q : E → Fin n} (hq : Measurable q)
    (f : Fin n → ℝ) :
    (∫ z, f (q z) ∂μ) = ∑ i, centerWeight μ q i * f i := by
  rw [← integral_map hq.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    integral_fintype .of_finite]
  simp [centerWeight, measureReal_def, Measure.map_apply hq (measurableSet_singleton _)]

private theorem quantization {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [SFinite ν]
    (n : ℕ) (centers : Fin n → E) (q : E → Fin n) (K : E → ℝ) (L h : ℝ)
    (hq : Measurable q) (hL : 0 ≤ L)
    (hfill : ∀ᵐ z ∂μ, dist z (centers (q z)) ≤ h)
    (hshift : ∀ u v : E, (∫ y, |K (y-u) - K (y-v)| ∂ν) ≤ L * dist u v)
    (hA : Integrable (fun z : E × E => K (z.2-z.1)) (μ.prod ν))
    (hB : Integrable (fun z : E × E => K (z.2-centers (q z.1))) (μ.prod ν)) :
    centerWeight μ q ∈ stdSimplex ℝ (Fin n) ∧
    (∀ y : E, (∫ z, K (y-centers (q z)) ∂μ) =
      ∑ i, centerWeight μ q i * K (y-centers i)) ∧
    (∫ y, |(∫ z, K (y-z) ∂μ) - ∑ i, centerWeight μ q i * K (y-centers i)| ∂ν) ≤ L*h := by
  have hw : centerWeight μ q ∈ stdSimplex ℝ (Fin n) := by
    refine ⟨fun i => ENNReal.toReal_nonneg, ?_⟩
    simpa using (average_partition μ hq (fun _ => (1 : ℝ))).symm
  have hmix (y : E) : (∫ z, K (y-centers (q z)) ∂μ) =
      ∑ i, centerWeight μ q i * K (y-centers i) :=
    average_partition μ hq (fun i => K (y-centers i))
  refine ⟨hw, hmix, ?_⟩
  let F (z y : E) := K (y-z)-K (y-centers (q z))
  have hF : Integrable (Function.uncurry F) (μ.prod ν) := hA.sub hB
  have heq : ∀ᵐ y ∂ν, (∫ z, F z y ∂μ) =
      (∫ z, K (y-z) ∂μ) - ∑ i, centerWeight μ q i * K (y-centers i) := by
    filter_upwards [hA.prod_left_ae, hB.prod_left_ae] with y ha hb
    rw [← hmix, ← integral_sub ha hb]
  calc
    _ = ∫ y, ‖∫ z, F z y ∂μ‖ ∂ν := by
      apply integral_congr_ae
      filter_upwards [heq] with y hy
      rw [hy, Real.norm_eq_abs]
    _ ≤ ∫ y, ∫ z, ‖F z y‖ ∂μ ∂ν :=
      integral_mono hF.integral_prod_right.norm hF.integral_norm_prod_right
        (fun y => norm_integral_le_integral_norm _)
    _ = ∫ z, ∫ y, ‖F z y‖ ∂ν ∂μ := (integral_integral_swap hF.norm).symm
    _ ≤ ∫ _ : E, L*h ∂μ := by
      apply integral_mono_ae hF.integral_norm_prod_left (integrable_const _)
      filter_upwards [hfill] with z hz
      exact (by simpa only [F, Real.norm_eq_abs] using hshift z (centers (q z)) :
        (∫ y, ‖F z y‖ ∂ν) ≤ L * dist z (centers (q z))).trans
        (mul_le_mul_of_nonneg_left hz hL)
    _ = _ := by simp

private theorem optimum_weights {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] (n : ℕ) (i₀ : Fin n) (p : Fin n → E → ℝ) (m M : ℝ)
    (hm : 0 < m) (hp : ∀ i, Measurable (p i))
    (hpB : ∀ i x, m ≤ p i x ∧ p i x ≤ M) :
    ConvexOn ℝ (stdSimplex ℝ (Fin n)) (expectedNegLog μ p) ∧
    ∃ w ∈ stdSimplex ℝ (Fin n), ∀ v ∈ stdSimplex ℝ (Fin n),
      expectedNegLog μ p w ≤ expectedNegLog μ p v := by
  let Δ := stdSimplex ℝ (Fin n)
  let F (w : Fin n → ℝ) (x : E) := -Real.log (blend p w x)
  let B := max |Real.log m| |Real.log M|
  have hb (w : Fin n → ℝ) (hw : w ∈ Δ) (x : E) : blend p w x ∈ Icc m M :=
    (convex_Icc m M).sum_mem (fun i _ => hw.1 i) hw.2 fun i _ => hpB i x
  have hF_meas (w : Fin n → ℝ) : Measurable (F w) :=
    (Real.measurable_log.comp (Finset.measurable_sum _ fun i _ => measurable_const.mul (hp i))).neg
  have hF_bound (w : Fin n → ℝ) (hw : w ∈ Δ) (x : E) : ‖F w x‖ ≤ B := by
    simpa [F, B] using abs_le_max_abs_abs (Real.log_le_log hm (hb w hw x).1)
      (Real.log_le_log (hm.trans_le (hb w hw x).1) (hb w hw x).2)
  have hInt (w : Fin n → ℝ) (hw : w ∈ Δ) : Integrable (F w) μ :=
    (integrable_const B).mono' (hF_meas w).aestronglyMeasurable
      (Eventually.of_forall (hF_bound w hw))
  have hC : ContinuousOn (expectedNegLog μ p) Δ :=
    continuousOn_of_dominated (fun w _ => (hF_meas w).aestronglyMeasurable)
      (fun w hw => .of_forall (hF_bound w hw)) (integrable_const B) (.of_forall fun x w hw =>
        (((continuous_finset_sum _ fun i _ => by fun_prop : Continuous fun v : Fin n → ℝ =>
          blend p v x).continuousAt).log (hm.trans_le (hb w hw x).1).ne').neg.continuousWithinAt)
  have hCv : Convex ℝ Δ := convex_stdSimplex ℝ _
  constructor
  · refine ⟨hCv,?_⟩
    intro w hw v hv a b ha hb' hab
    have hmix := hCv hw hv ha hb' hab
    have hblend (x : E) : blend p (a • w + b • v) x = a*blend p w x+b*blend p v x := by
      simp [blend, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    change (∫ x, F (a • w + b • v) x ∂μ) ≤ a*(∫ x, F w x ∂μ)+b*(∫ x, F v x ∂μ)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hInt w hw).const_mul a) ((hInt v hv).const_mul b)]
    apply integral_mono (hInt _ hmix) (((hInt w hw).const_mul a).add ((hInt v hv).const_mul b))
    intro x
    have hh := strictConcaveOn_log_Ioi.concaveOn.2
      (show blend p w x ∈ Ioi 0 from hm.trans_le (hb w hw x).1)
      (show blend p v x ∈ Ioi 0 from hm.trans_le (hb v hv x).1) ha hb' hab
    change a*Real.log (blend p w x)+b*Real.log (blend p v x) ≤
      Real.log (a*blend p w x+b*blend p v x) at hh
    simp only [F, hblend, Pi.add_apply]
    linarith only [hh]
  · exact (isCompact_stdSimplex ℝ (Fin n)).exists_isMinOn
      ⟨Pi.single i₀ 1,single_mem_stdSimplex ℝ i₀⟩ hC

theorem OMA.solution : type_of% @OMA.S_mo_264858.main :=
  ⟨fun _ _ _ => quantization, fun _ _ => optimum_weights⟩
