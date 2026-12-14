import OMAStatements.S_mo_393042
import Mathlib

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal Topology

-- For a simple function s, the map x ↦ edist (s x) x is measurable in any metric space
-- (no second countability needed): its preimages are finite unions of measurable pieces.
lemma OMA.meas_edist_simple {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (s : SimpleFunc X X) : Measurable (fun x => edist (s x) x) := by
  intro T hT
  have h : (fun x => edist (s x) x) ⁻¹' T =
      ⋃ y ∈ s.range, (s ⁻¹' {y} ∩ (fun x => edist y x) ⁻¹' T) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, exists_prop]
    constructor
    · intro hx
      exact ⟨s x, SimpleFunc.mem_range_self s x, rfl, hx⟩
    · rintro ⟨y, -, hy, hx⟩
      rw [hy]; exact hx
  rw [h]
  exact Finset.measurableSet_biUnion _ (fun y _ =>
    (s.measurableSet_fiber y).inter ((continuous_const.edist continuous_id).measurable hT))

theorem OMA.solution : type_of% @OMA.S_mo_393042.main := by
  intro X _ _ _ x₀ μ _ hfin
  constructor
  · intro h
    choose F π h1 h2 h3 using fun n : ℕ => h ((n : ℝ≥0∞)⁻¹) (by simp)
    refine ⟨closure (⋃ n, (F n : Set X)), isClosed_closure, ?_, ?_⟩
    · exact (Set.countable_iUnion fun n => (F n).countable_toSet).isSeparable.closure
    · set S := closure (⋃ n, (F n : Set X)) with hS
      have hmeas : Measurable (fun x => Metric.infEDist x S) := measurable_infEDist
      have hle : ∀ n : ℕ, ∫⁻ x, Metric.infEDist x S ∂μ < (n : ℝ≥0∞)⁻¹ := by
        intro n
        calc ∫⁻ x, Metric.infEDist x S ∂μ
            = ∫⁻ x, Metric.infEDist x S ∂((π n).map Prod.fst) := by rw [h1 n]
          _ = ∫⁻ p, Metric.infEDist p.1 S ∂(π n) := lintegral_map hmeas measurable_fst
          _ ≤ ∫⁻ p, edist p.1 p.2 ∂(π n) := by
            apply lintegral_mono_ae
            filter_upwards [h2 n] with p hp
            exact Metric.infEDist_le_edist_of_mem
              (subset_closure (mem_iUnion.2 ⟨n, Finset.mem_coe.2 hp⟩))
          _ < _ := h3 n
      have hzero : ∫⁻ x, Metric.infEDist x S ∂μ = 0 := by
        by_contra hne
        obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hne
        exact absurd (hle n) (not_lt.2 hn.le)
      rw [lintegral_eq_zero_iff hmeas] at hzero
      filter_upwards [hzero] with x hx
      exact (Metric.mem_iff_infEDist_zero_of_closed isClosed_closure).2 hx
  · rintro ⟨S, hSc, hSsep, hSae⟩ ε hε
    obtain ⟨y₀, hy₀⟩ : S.Nonempty := by
      obtain ⟨x, hx⟩ := hSae.exists
      exact ⟨x, hx⟩
    haveI : SeparableSpace S := hSsep.separableSpace
    set s : ℕ → SimpleFunc X X :=
      fun n => SimpleFunc.approxOn id measurable_id S y₀ hy₀ n with hs
    have hbound_fin : ∫⁻ x, edist y₀ x ∂μ ≠ ∞ := by
      have hle : ∫⁻ x, edist y₀ x ∂μ ≤ ∫⁻ x, (edist y₀ x₀ + edist x x₀) ∂μ := by
        apply lintegral_mono
        intro x
        calc edist y₀ x ≤ edist y₀ x₀ + edist x₀ x := edist_triangle _ _ _
          _ = edist y₀ x₀ + edist x x₀ := by rw [edist_comm x₀ x]
      refine (hle.trans_lt ?_).ne
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      exact ENNReal.add_lt_top.2 ⟨edist_lt_top _ _, hfin⟩
    have htend : Tendsto (fun n => ∫⁻ x, edist (s n x) x ∂μ) atTop
        (𝓝 (∫⁻ _, (0 : ℝ≥0∞) ∂μ)) := by
      apply tendsto_lintegral_of_dominated_convergence (fun x => edist y₀ x)
      · intro n
        exact OMA.meas_edist_simple (s n)
      · intro n
        exact Eventually.of_forall
          (fun x => SimpleFunc.edist_approxOn_le measurable_id hy₀ x n)
      · exact hbound_fin
      · filter_upwards [hSae] with x hx
        have h1 := SimpleFunc.tendsto_approxOn (f := id) measurable_id hy₀ (x := x)
          (subset_closure hx)
        exact tendsto_iff_edist_tendsto_0.1 h1
    rw [lintegral_zero] at htend
    obtain ⟨n, hn⟩ := ((tendsto_order.1 htend).2 ε hε).exists
    have hm : Measurable (fun x => (x, s n x)) := measurable_id.prodMk (s n).measurable
    refine ⟨(s n).range, μ.map (fun x => (x, s n x)), ?_, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst hm]
      exact Measure.map_id
    · rw [ae_map_iff hm.aemeasurable]
      · exact Eventually.of_forall (fun x => SimpleFunc.mem_range_self _ x)
      · exact measurable_snd (Finset.measurableSet _)
    · calc ∫⁻ p, edist p.1 p.2 ∂(μ.map (fun x => (x, s n x)))
          ≤ ∫⁻ x, edist x (s n x) ∂μ := lintegral_map_le _ _
        _ = ∫⁻ x, edist (s n x) x ∂μ := by simp only [edist_comm]
        _ < ε := hn
