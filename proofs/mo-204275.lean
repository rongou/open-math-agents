import OMAStatements.S_mo_204275
import Mathlib
open OMA.S_mo_204275
theorem OMA.solution : type_of% @OMA.S_mo_204275.main := by
  intro s t
  have h : 0 < 1 + s^2 + t^2 := by positivity
  have hw : 1 + w s t = 2 / (1 + s^2 + t^2) := by simp only [w]; field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [u, v, w]; field_simp; ring
  · rw [hw]; simp only [u]; field_simp
  · rw [hw]; simp only [v]; field_simp
