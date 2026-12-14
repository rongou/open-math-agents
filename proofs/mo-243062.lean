import OMAStatements.S_mo_243062
import Mathlib
open MeasureTheory ProbabilityTheory OMA.S_mo_243062
theorem OMA.solution : type_of% @OMA.S_mo_243062.main := by
  intro V _ _ E P _ Q _ hQ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω v
    constructor
    · exact Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
    · intro B hB
      exact Measure.map_apply measurable_subtype_coe hB
  · intro n
    exact measurable_pi_apply n
  · intro n
    exact (measurable_pi_apply n).comp measurable_snd
  · intro ω n h k hpos
    have ht := hQ ω n h {k} (measurableSet_singleton k)
    change Q ω (history n h ∩ {x | x (n + 1) = k}) =
      Q ω (history n h) * transition ω (h n) {k} at ht
    rw [ht, mul_comm, ENNReal.mul_div_cancel_right hpos (measure_ne_top _ _)]
    exact Measure.map_apply measurable_subtype_coe (measurableSet_singleton k)
  · exact Measure.snd_compProd P Q
  · intro A hA
    rw [Measure.map_apply measurable_snd hA,
      Measure.compProd_apply (measurable_snd hA)]
    rfl
