import OMAStatements.S_mo_481312

-- Credit: @bigdegenenergy

namespace OMA.R_mo_481312_R1

open MeasureTheory Filter Topology
open OMA.S_mo_481312 (IsMinimalSystem genericPoints IsFSigma)

/-- Countable generic-set case: minimality forces density, and a countable
union of singletons in a compact metric space without isolated points cannot
be both dense and `Gδ`. No invariance of the measure is needed for this step. -/
def H1 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    (T : X → X) (μ : Measure X),
    (∀ x : X, ¬ IsOpen ({x} : Set X)) → Continuous T → IsMinimalSystem T →
    (genericPoints T μ).Nonempty → (genericPoints T μ).Countable →
    IsFSigma (genericPoints T μ) ∧ ¬ IsGδ (genericPoints T μ)

/-- Open construction step for the countable-set route: produce a continuous
minimal system without isolated points and an invariant Borel probability
measure with at least one and at most countably many generic points. This is
a sufficient construction problem, not claimed to be equivalent to the target. -/
def H2 : Prop :=
  ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
    (_ : BorelSpace X) (T : X → X) (μ : Measure X),
    (∀ x : X, ¬ IsOpen ({x} : Set X)) ∧ Continuous T ∧ IsMinimalSystem T ∧
    IsProbabilityMeasure μ ∧ μ.map T = μ ∧
    (genericPoints T μ).Nonempty ∧ (genericPoints T μ).Countable

private lemma mapsTo_genericPoints {X : Type} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] (T : X → X) (μ : Measure X) :
    Set.MapsTo T (genericPoints T μ) (genericPoints T μ) := by
  intro x hx f
  have hlim : Tendsto (fun N : ℕ => birkhoffAverage ℝ T (fun y => f y) N x)
      atTop (𝓝 (∫ y, f y ∂μ)) := hx f
  have hb : Bornology.IsBounded (Set.range (f : X → ℝ)) :=
    (isCompact_range f.continuous).isBounded
  have hshift := tendsto_birkhoffAverage_apply_sub_birkhoffAverage' ℝ hb T x
  simpa only [sub_add_cancel, zero_add] using hshift.add hlim

theorem countable_case : H1 := by
  intro X _ _ _ T μ hno hT hmin hne hc
  have hforward := mapsTo_genericPoints T μ
  have hd : Dense (genericPoints T μ) :=
    dense_iff_closure_eq.mpr
      (hmin _ isClosed_closure (hne.mono subset_closure) (hforward.closure hT).image_subset)
  obtain ⟨a, ha⟩ := hc.exists_eq_range hne
  have hcover : genericPoints T μ = ⋃ n : ℕ, ({a n} : Set X) :=
    ha.trans (Set.iUnion_singleton_eq_range a).symm
  refine ⟨⟨fun n => {a n}, fun _ => isClosed_singleton, hcover⟩, ?_⟩
  intro hg
  -- The Baire theorem would force the union of the singleton interiors to be dense.
  have hdi : Dense (⋃ n : ℕ, interior ({a n} : Set X)) :=
    hg.dense_iUnion_interior_of_closed hd (fun _ => isClosed_singleton) hcover.subset
  have hi (n : ℕ) : interior ({a n} : Set X) = ∅ :=
    interior_eq_empty_iff_dense_compl.mpr (dense_compl_singleton_iff_not_open.mpr (hno (a n)))
  obtain ⟨x, _⟩ := hne
  have hx := hdi x
  simpa only [hi, Set.iUnion_empty, closure_empty, Set.mem_empty_iff_false] using hx

theorem main : H1 → H2 → type_of% @OMA.S_mo_481312.main := by
  intro h1 h2
  obtain ⟨X, m, c, s, b, T, μ, hno, hT, hmin, hprob, hinv, hne, hc⟩ := h2
  obtain ⟨hF, hG⟩ := @h1 X m c s T μ hno hT hmin hne hc
  exact ⟨X, m, c, s, b, T, μ, hT, hmin, hprob, hinv, hF, hG⟩

end OMA.R_mo_481312_R1
