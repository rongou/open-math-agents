import OMAStatements.S_mo_337663
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337663.main := by
  refine ⟨fun x y => ⟨?_, ?_⟩, fun x y u v _ h => by linarith, by norm_num⟩
  · simp
  · simp
    norm_num
