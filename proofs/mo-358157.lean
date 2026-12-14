import OMAStatements.S_mo_358157

open OMA.S_mo_358157
open Set

theorem OMA.solution : type_of% @OMA.S_mo_358157.main := by
  intro X Y tX lcX hX scX mX bX tY lcY hY mY bY i hc hi
  have closed_image_measurable (s : Set X) (hs : IsClosed s) :
      MeasurableSet (i '' s) := by
    have hsigma : IsSigmaCompact s :=
      (isSigmaCompact_univ (X := X)).of_isClosed_subset hs (Set.subset_univ s)
    obtain ⟨K, hK, hUnion⟩ := hsigma.image_of_continuousOn hc.continuousOn
    change (⋃ n, K n) = i '' s at hUnion
    rw [← hUnion]
    exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet
  have hrange : MeasurableSet (Set.range i) := by
    simpa only [Set.image_univ] using closed_image_measurable Set.univ isClosed_univ
  have hcomap : mX ≤ MeasurableSpace.comap i mY := by
    rw [@BorelSpace.measurable_eq X tX mX bX, borel_eq_generateFrom_isClosed]
    apply MeasurableSpace.generateFrom_le
    intro s hs
    exact MeasurableSpace.measurableSet_comap.mpr
      ⟨i '' s, closed_image_measurable s hs, Set.preimage_image_eq s hi⟩
  have he : MeasurableEmbedding i :=
    MeasurableEmbedding.iff_comap_eq.mpr
      ⟨hi, le_antisymm hc.measurable.comap_le hcomap, hrange⟩
  refine ⟨he, he.equivRange, ?_⟩
  intro x
  rw [he.equivRange_apply]
