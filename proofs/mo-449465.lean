import OMAStatements.S_mo_449465
import Mathlib

open OMA.S_mo_449465 Matrix in
-- Witnesses u = 1, v = 2; for the gauge part compare the (1,0) entries: 1 versus 2.
theorem OMA.solution : type_of% @OMA.S_mo_449465.main := by
  intro d e
  constructor
  · refine ⟨1, (2 : ℚ) • (1 : Mat), isUnit_one, ?_, by simp, ?_, ?_⟩
    · rw [Matrix.isUnit_iff_isUnit_det]
      simp
    · simp
    · simp [d, e]
  · rintro ⟨a, b, h⟩
    have h1 := congr_fun (congr_fun h 1) 0
    simp [d, e, OMA.S_mo_449465.gauge, mulT, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply] at h1
