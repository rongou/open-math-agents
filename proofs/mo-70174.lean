import OMAStatements.S_mo_70174
import Mathlib
open MeasureTheory Set MeasurableSpace MeasureTheory.Measure

theorem OMA.solution : type_of% @OMA.S_mo_70174.main := by
  intro X Y _ _ _ _ _ _ _ _ _ _ μ ν ρ _ _ _ S T hm hS hT eS eT hr ha hb
  have hx : ρ.map Prod.fst = μ := by
    apply ext_of_generate_finite S eS hS
    · intro s hs
      rw [map_apply measurable_fst (eS.symm ▸ measurableSet_generateFrom hs), ha s hs]
    · rw [map_apply measurable_fst MeasurableSet.univ, preimage_univ, hr]
  have hy : ρ.map Prod.snd = ν := by
    apply ext_of_generate_finite T eT hT
    · intro s hs
      rw [map_apply measurable_snd (eT.symm ▸ measurableSet_generateFrom hs), hb s hs]
    · rw [map_apply measurable_snd MeasurableSet.univ, preimage_univ, hr, hm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [← hx, map_apply measurable_fst hs]
  · intro s hs
    rw [← hy, map_apply measurable_snd hs]
  · intro f
    rw [← hx, integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
  · intro g
    rw [← hy, integral_map measurable_snd.aemeasurable g.continuous.aestronglyMeasurable]
