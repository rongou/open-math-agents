import OMAStatements.S_mo_266771
import Mathlib
open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_266771.main := by
  intro Y t hY hA hB
  have h1 := Measure.sub_mem_nhds_zero_of_addHaar_pos volume (Y ∩ Set.Iio t) (hY.inter measurableSet_Iio) hA
  have h2 := Measure.sub_mem_nhds_zero_of_addHaar_pos volume (Y ∩ Set.Ioi t) (hY.inter measurableSet_Ioi) hB
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem h1 h2)
  have hd : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  obtain ⟨⟨a, ha, a', ha', hA'⟩, ⟨b, hb, b', hb', hB'⟩⟩ := hball hd
  exact ⟨a', ha'.1, a, ha.1, b', hb'.1, b, hb.1, by linarith, lt_trans ha.2 hb'.2,
    by linarith, by linarith⟩
