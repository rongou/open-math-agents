import OMAStatements.S_mo_181931
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_181931.main := by
  intro K P _ _ rank det degree line hr hd v target hdeg
  refine ⟨v - line (det v) + line target, by simp [hr], by simp [hd], by simp [hd, hdeg]⟩
