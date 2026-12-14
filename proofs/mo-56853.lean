import OMAStatements.S_mo_56853
import Mathlib

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology unitInterval

private lemma cdf_cont (m : Measure ℝ) [IsProbabilityMeasure m] [NullSingletonClass m] : Continuous (cdf m) := by
  apply continuous_iff_continuousAt.2
  intro x
  have h := (cdf m).measure_singleton x
  rw [measure_cdf, measure_singleton] at h
  apply (monotone_cdf m).continuousAt_iff_leftLim_eq_rightLim.mpr
  rw [(cdf m).rightLim_eq]
  apply le_antisymm ((monotone_cdf m).leftLim_le le_rfl)
  exact sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp h.symm)

private lemma cdf_uniform (m : Measure ℝ) [IsProbabilityMeasure m] [NullSingletonClass m] :
    ∃ u : ℝ → I, MeasurePreserving u m volume := by
  let u : ℝ → I := fun x => ⟨cdf m x, cdf_nonneg m x, cdf_le_one m x⟩
  have hc := cdf_cont m
  have hucont : Continuous u := Continuous.subtype_mk hc (fun x => ⟨cdf_nonneg m x, cdf_le_one m x⟩)
  have hu : Measurable u := hucont.measurable
  refine ⟨u, hu, Measure.ext_of_Iic _ _ fun a => ?_⟩
  rw [Measure.map_apply hu measurableSet_Iic, unitInterval.volume_Iic]
  by_cases ha : (a : ℝ) = 1
  · have he : u ⁻¹' Iic a = univ := eq_univ_of_forall fun x => show cdf m x ≤ (a : ℝ) by rw [ha]; exact cdf_le_one m x
    simp [he, ha]
  · have halt : (a : ℝ) < 1 := lt_of_le_of_ne a.2.2 ha
    let A := u ⁻¹' Iic a
    have hA : IsClosed A := isClosed_le hc continuous_const
    obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop m).eventually (lt_mem_nhds halt)).exists
    have hbd : BddAbove A := ⟨b, fun x hx => le_of_not_gt fun hh => (not_lt_of_ge (show cdf m x ≤ (a:ℝ) from hx)) (hb.trans_le ((monotone_cdf m) hh.le))⟩
    have hlow (ha0 : 0 < (a : ℝ)) : ∃ x, cdf m x = (a : ℝ) := by
      obtain ⟨c,hc'⟩ := ((tendsto_cdf_atBot m).eventually (gt_mem_nhds ha0)).exists
      rcases isPreconnected_univ.intermediate_value (mem_univ c) (mem_univ b) hc.continuousOn ⟨hc'.le,hb.le⟩ with ⟨w, -, hw⟩
      exact ⟨w, hw⟩
    by_cases hn : A.Nonempty
    · let x := sSup A
      have hx : x ∈ A := hA.csSup_mem hn hbd
      have he : A = Iic x := Set.ext fun z => ⟨fun hz => le_csSup hbd hz, fun hz => (monotone_cdf m hz).trans (show cdf m x ≤ (a:ℝ) from hx)⟩
      have heq : cdf m x = (a : ℝ) := by
        apply le_antisymm hx
        by_cases hpos : 0 < (a:ℝ)
        · obtain ⟨w,hw⟩ := hlow hpos
          exact hw ▸ monotone_cdf m (le_csSup hbd (show w ∈ A from hw.le))
        · exact (le_of_not_gt hpos).trans (cdf_nonneg m x)
      change m A = _
      rw [he, ← heq, cdf_eq_real]
      simp [Measure.real]
    · have hz : (a:ℝ) = 0 := by
        apply le_antisymm _ a.2.1
        by_contra! hp
        obtain ⟨w,hw⟩ := hlow hp
        exact hn ⟨w,hw.le⟩
      change m A = _
      simp [not_nonempty_iff_eq_empty.mp hn,hz]

theorem OMA.solution : type_of% @OMA.S_mo_56853.main := by
  intro n μ ν hμ hν _ _ γ _ _ _ _ hac
  cases n with
  | zero =>
    refine ⟨id, measurable_id, ?_⟩
    rw [Measure.map_id]
    ext s hs
    rcases Set.eq_empty_or_nonempty s with h | ⟨a, ha⟩
    · simp [h]
    · have h : s = Set.univ := Set.eq_univ_of_forall fun b => Subsingleton.elim a b ▸ ha
      simp [h]
  | succ n =>
    let X := EuclideanSpace ℝ (Fin (n+1))
    have : NullSingletonClass μ := ⟨fun x => hac (measure_singleton x)⟩
    let e := embeddingReal X
    have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal X
    have : IsProbabilityMeasure (μ.map e) := Measure.isProbabilityMeasure_map he.measurable.aemeasurable
    have : NullSingletonClass (μ.map e) := by
      constructor
      intro y
      rw [he.map_apply]
      by_cases hy : y ∈ range e
      · obtain ⟨x,rfl⟩ := hy
        have hp : e ⁻¹' {e x} = {x} := by ext z; exact he.injective.eq_iff
        simp [hp]
      · have hem : e ⁻¹' {y} = ∅ := by aesop
        simp [hem]
    obtain ⟨u,hu⟩ := cdf_uniform (μ.map e)
    obtain ⟨v,hv,hv'⟩ := ν.exists_measurable_map_eq
    exact ⟨v ∘ u ∘ e, hv.comp (hu.measurable.comp he.measurable), by rw [← Measure.map_map hv (hu.measurable.comp he.measurable), ← Measure.map_map hu.measurable he.measurable, hu.map_eq, hv']⟩
