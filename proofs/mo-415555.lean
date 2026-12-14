import OMAStatements.S_mo_415555
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_415555.main := by

  intro E _ _ _
  constructor
  · rintro ⟨m, hm⟩
    have h1 := (hm E m (@MeasureTheory.Measure.dirac E m 0)
      (@MeasureTheory.Measure.dirac.isProbabilityMeasure E m 0) id).mpr (@measurable_id E m)
    have h2 := h1.isSeparable_range
    rw [Set.range_id] at h2
    exact TopologicalSpace.isSeparable_univ_iff.mp h2
  · intro hsep
    haveI := hsep
    haveI : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
    refine ⟨borel E, ?_⟩
    intro Ω mΩ P hP X
    letI : MeasurableSpace E := borel E
    haveI : BorelSpace E := ⟨rfl⟩
    exact stronglyMeasurable_iff_measurable
