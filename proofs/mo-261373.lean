import OMAStatements.S_mo_261373
import Mathlib

open MeasureTheory

private lemma bl261373_conv {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    Convex ℝ (OMA.S_mo_261373.meanSpace ν) := by
  rintro x ⟨P, hP, hac, hint, hx⟩ y ⟨Q, hQ, hacQ, hintQ, hy⟩ a b ha hb hab
  refine ⟨ENNReal.ofReal a • P + ENNReal.ofReal b • Q, ?_, ?_, ?_, ?_⟩
  · constructor
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  · intro s hs
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hac hs, hacQ hs, mul_zero, add_zero]
  · exact (hint.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hintQ.smul_measure ENNReal.ofReal_ne_top)
  · have hint' : Integrable (fun x => x) P := hint
    have hintQ' : Integrable (fun x => x) Q := hintQ
    rw [integral_add_measure (hint'.smul_measure ENNReal.ofReal_ne_top)
      (hintQ'.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
    rw [hx, hy]

private lemma bl261373_supp {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ν] :
    ν.support ⊆ closure (OMA.S_mo_261373.meanSpace ν) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro r hr
  have hr2 : 0 < r / 2 := half_pos hr
  have hpos : 0 < ν (Metric.ball x (r / 2)) :=
    (Measure.mem_support_iff_forall x).mp hx _ (Metric.ball_mem_nhds x hr2)
  obtain ⟨k, hk⟩ : ∃ k, ν (Metric.ball x (r / 2) ∩ spanningSets ν k) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : ν (⋃ k, Metric.ball x (r / 2) ∩ spanningSets ν k) = 0 := measure_iUnion_null hcon
    rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ] at this
    exact hpos.ne' this
  set A := Metric.ball x (r / 2) ∩ spanningSets ν k with hA
  have hAm : MeasurableSet A := measurableSet_ball.inter (measurableSet_spanningSets ν k)
  have hAfin : ν A ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (measure_spanningSets_lt_top ν k)).ne
  set P := (ν A)⁻¹ • ν.restrict A with hPdef
  have hPprob : IsProbabilityMeasure P := by
    constructor
    simp only [hPdef, Measure.coe_smul, Pi.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hk hAfin
  have hcinv : (ν A)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hk
  have hint : Integrable id P := by
    have h1 : IntegrableOn id A ν := by
      refine Measure.integrableOn_of_bounded (M := ‖x‖ + r / 2) hAfin
        measurable_id.aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem hAm (fun y hy => ?_)
      have hy' : dist y x < r / 2 := hy.1
      calc ‖id y‖ = ‖y‖ := rfl
        _ ≤ ‖x‖ + ‖y - x‖ := by
            have := norm_add_le x (y - x)
            simpa using this
        _ ≤ ‖x‖ + r / 2 := by
            rw [← dist_eq_norm]; linarith
    exact h1.smul_measure hcinv
  have hae : ∀ᵐ y ∂P, id y ∈ Metric.closedBall x (r / 2) := by
    have : ∀ᵐ y ∂(ν.restrict A), id y ∈ Metric.closedBall x (r / 2) :=
      ae_restrict_of_forall_mem hAm (fun y hy => Metric.ball_subset_closedBall hy.1)
    exact Measure.ae_smul_measure this _
  have hmem := (convex_closedBall x (r / 2)).integral_mem Metric.isClosed_closedBall hae hint
  refine ⟨∫ y, y ∂P, ⟨P, hPprob, ?_, hint, rfl⟩, ?_⟩
  · exact Measure.smul_absolutelyContinuous.trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  · rw [Metric.mem_closedBall] at hmem
    rw [dist_comm]
    calc dist (∫ y, y ∂P) x ≤ r / 2 := hmem
      _ < r := by linarith

theorem OMA.solution : type_of% @OMA.S_mo_261373.main := by
  intro d ν hν
  set M := OMA.S_mo_261373.meanSpace ν with hM
  have hMconv : Convex ℝ M := bl261373_conv ν
  have hsc : Convex ℝ (OMA.S_mo_261373.convexSupport ν) := (convex_convexHull ℝ _).closure
  have h2 : OMA.S_mo_261373.convexSupport ν ⊆ closure M :=
    closure_minimal (convexHull_min (bl261373_supp ν) hMconv.closure) isClosed_closure
  refine ⟨?_, h2, ?_⟩
  · rintro μ ⟨P, hP, hac, hint, hmean⟩
    have hae : ∀ᵐ x ∂P, id x ∈ OMA.S_mo_261373.convexSupport ν := by
      have h0 : ν ν.supportᶜ = 0 := Measure.measure_compl_support
      have h0P : P ν.supportᶜ = 0 := hac h0
      refine ae_iff.mpr (measure_mono_null (fun x hx => ?_) h0P)
      simp only [Set.mem_setOf_eq] at hx
      intro hxs
      exact hx (subset_closure (subset_convexHull ℝ _ hxs))
    rw [← hmean]
    exact hsc.integral_mem isClosed_closure hae hint
  · intro μ hμ
    have h1 : μ ∈ interior (closure M) := interior_mono h2 hμ
    have hMint : (interior M).Nonempty := by
      rw [hMconv.interior_nonempty_iff_affineSpan_eq_top]
      have htop : affineSpan ℝ (closure M) = ⊤ :=
        hMconv.closure.interior_nonempty_iff_affineSpan_eq_top.mp ⟨μ, h1⟩
      apply eq_top_iff.mpr
      rw [← htop]
      apply affineSpan_le.mpr
      exact closure_minimal (subset_affineSpan ℝ M)
        (AffineSubspace.closed_of_finiteDimensional _)
    rw [hMconv.interior_closure_eq_interior_of_nonempty_interior hMint] at h1
    exact interior_subset h1
