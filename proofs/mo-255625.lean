import OMAStatements.S_mo_255625
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_255625.main := by
  intro d e p g B hp hpi _ hpg hg hm hB hfr
  set F : OMA.S_mo_255625.Space d → OMA.S_mo_255625.Space e → ℝ :=
    fun t y => B.indicator p (t, y) with hF
  have hpm : Measurable p := hp.measurable
  have hFm : ∀ t, AEStronglyMeasurable (F t) volume := fun t =>
    ((hpm.indicator hB).comp measurable_prodMk_left).aestronglyMeasurable
  have hF0 : ∀ t y, 0 ≤ F t y := fun t y => by
    simp only [hF]; exact Set.indicator_nonneg (fun z _ => by
      obtain ⟨a, b⟩ := z; exact (hpg a b).1) _
  have hFp : ∀ t y, F t y ≤ p (t, y) := fun t y => by
    simp only [hF]; exact Set.indicator_le_self' (fun z _ => by
      obtain ⟨a, b⟩ := z; exact (hpg a b).1) _
  have hFb : ∀ t, ∀ᵐ y ∂volume, ‖F t y‖ ≤ g y := fun t => Filter.Eventually.of_forall
    (fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 t y)]; exact (hFp t y).trans (hpg t y).2)
  have hpb : ∀ t, ∀ᵐ y ∂volume, ‖p (t, y)‖ ≤ g y := fun t => Filter.Eventually.of_forall
    (fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hpg t y).1]; exact (hpg t y).2)
  have hpsm : ∀ t, AEStronglyMeasurable (fun y => p (t, y)) volume := fun t =>
    (hpm.comp measurable_prodMk_left).aestronglyMeasurable
  have hFint : ∀ t, Integrable (F t) volume := fun t => hg.mono' (hFm t) (hFb t)
  have hpint : ∀ t, Integrable (fun y => p (t, y)) volume := fun t => hg.mono' (hpsm t) (hpb t)
  have hmc : Continuous (OMA.S_mo_255625.marginal p) :=
    continuous_of_dominated hpsm hpb hg (Filter.Eventually.of_forall
      (fun y => hp.comp (Continuous.prodMk_left y)))
  have hnc : Continuous (fun t => ∫ y, F t y) := by
    rw [continuous_iff_continuousAt]
    intro t₀
    refine continuousAt_of_dominated (Filter.Eventually.of_forall hFm)
      (Filter.Eventually.of_forall hFb) hg ?_
    filter_upwards [hfr t₀] with y hy
    have hc : Continuous (fun t => ((t, y) : OMA.S_mo_255625.Space d × OMA.S_mo_255625.Space e)) :=
      Continuous.prodMk_left y
    rw [frontier, Set.mem_sdiff, not_and_or, not_not] at hy
    rcases hy with hy | hy
    · have hev : ∀ᶠ t in nhds t₀, F t y = 0 := by
        have : ∀ᶠ z in nhds (t₀, y), z ∈ (closure B)ᶜ :=
          isClosed_closure.isOpen_compl.mem_nhds hy
        filter_upwards [hc.continuousAt.eventually this] with t ht
        simp only [hF]
        exact Set.indicator_of_notMem (fun h => ht (subset_closure h)) _
      have h0 : F t₀ y = 0 := hev.self_of_nhds
      exact (continuousAt_const (y := (0:ℝ))).congr (hev.mono fun t ht => ht.symm)
    · have hev : ∀ᶠ t in nhds t₀, F t y = p (t, y) := by
        have : ∀ᶠ z in nhds (t₀, y), z ∈ interior B := isOpen_interior.mem_nhds hy
        filter_upwards [hc.continuousAt.eventually this] with t ht
        simp only [hF]
        exact Set.indicator_of_mem (interior_subset ht) _
      exact ((hp.comp hc).continuousAt).congr (hev.mono fun t ht => ht.symm)
  refine ⟨fun t => (∫ y, F t y) / OMA.S_mo_255625.marginal p t,
    hnc.div hmc (fun t => (hm t).ne'), fun t => ⟨?_, ?_⟩, ?_⟩
  · exact div_nonneg (integral_nonneg (hF0 t)) (hm t).le
  · rw [div_le_one (hm t)]
    exact integral_mono (hFint t) (hpint t) (hFp t)
  · intro S hS
    have h1 : ∀ t, (∫ y, F t y) / OMA.S_mo_255625.marginal p t *
        OMA.S_mo_255625.marginal p t = ∫ y, F t y := fun t => div_mul_cancel₀ _ (hm t).ne'
    simp only [h1]
    rw [← setIntegral_indicator hB, ← Measure.prod_restrict, Measure.restrict_univ,
      integral_prod]
    have hmeq : (volume.restrict S).prod (volume : Measure (OMA.S_mo_255625.Space e)) =
        (volume.prod volume).restrict (S ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hmeq]
    exact (hpi.indicator hB).restrict
