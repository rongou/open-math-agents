import OMAStatements.S_mo_107013
import Mathlib
open OMA.S_mo_107013
theorem OMA.solution : type_of% @OMA.S_mo_107013.main := by
  rintro P ⟨_, _, rec⟩
  refine ⟨by norm_num, fun n => by positivity, fun n => by positivity, ?_⟩
  intro n x
  have h := rec n (1-x)
  dsimp
  have hn : (2*(n:ℝ)+1) ≠ 0 := by positivity
  field_simp
  linarith only [h]
