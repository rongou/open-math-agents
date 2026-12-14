import OMAStatements.S_mo_270722
import Mathlib
open MeasureTheory ProbabilityTheory Measure
open scoped ENNReal
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270722.main) := by
  intro h
  let ν : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • .dirac 1 + (2 : ℝ≥0∞)⁻¹ • .dirac (-1)
  have : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  have hd (f : ℝ → ℝ) (a) : Integrable f ((2 : ℝ≥0∞)⁻¹ • .dirac a) := (integrable_dirac (by simp)).smul_measure (by simp)
  obtain ⟨α, C, -, -, N, h⟩ := h ν ((hd _ 1).add_measure (hd _ (-1))) (by simp [ν, integral_add_measure (hd _ _) (hd _ _)]) ((hd _ 1).add_measure (hd _ (-1))) (by norm_num [ν, integral_add_measure (hd _ _) (hd _ _)])
  obtain ⟨g, hg, hg', -⟩ := h 1 one_pos _ ν (fun _ => id) (fun _ => measurable_id) .of_subsingleton (fun _ => map_id)
  have := measure_mono (μ := ν) (by simp : {1} ⊆ g ⁻¹' {g 1})
  rw [← map_apply hg (measurableSet_singleton _), hg', gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton _)] at this
  simp [ν] at this
