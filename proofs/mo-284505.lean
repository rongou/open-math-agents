import OMAStatements.S_mo_284505
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_284505.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Measure.dirac_apply' _ measurableSet_Icc]
    simp
  · rw [Measure.dirac_apply' _ measurableSet_Ioo]
    simp
  · rw [integral_dirac]
    simp
  · rw [integral_dirac]
    simp

