import OMAStatements.S_mo_153813

open OMA.S_mo_153813
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_153813.main := by
  intro n f hf hp c q hc hct hq A hA hP
  let B : Set (EuclideanSpace ℝ (Fin n)) := {x | c ≤ f x}
  let V : Measure (EuclideanSpace ℝ (Fin n)) := volume
  let P := V.withDensity f
  letI : IsProbabilityMeasure P := hp
  have hB : MeasurableSet B := measurableSet_le measurable_const hf
  have hBA : P B ≤ P A := hq.trans_le hP
  have hdiff : P (B \ A) ≤ P (A \ B) := by
    apply ENNReal.le_of_add_le_add_left (measure_ne_top P (B ∩ A))
    rw [measure_inter_add_sdiff B hA, Set.inter_comm B A, measure_inter_add_sdiff A hB]
    exact hBA
  have hlo : c * V (B \ A) ≤ P (B \ A) := by
    change c * V (B \ A) ≤ V.withDensity f (B \ A)
    rw [withDensity_apply f (hB.diff hA), ← setLIntegral_const]
    exact setLIntegral_mono' (hB.diff hA) fun x hx => hx.1
  have hhi : P (A \ B) ≤ c * V (A \ B) := by
    change V.withDensity f (A \ B) ≤ c * V (A \ B)
    rw [withDensity_apply f (hA.diff hB), ← setLIntegral_const]
    exact setLIntegral_mono' (hA.diff hB) fun x hx => le_of_lt (lt_of_not_ge hx.2)
  have hv := (ENNReal.mul_le_mul_iff_right hc.ne' hct).mp (hlo.trans (hdiff.trans hhi))
  change V B ≤ V A
  rw [← measure_inter_add_sdiff B hA, ← measure_inter_add_sdiff A hB, Set.inter_comm A B]
  exact add_le_add_right hv _
