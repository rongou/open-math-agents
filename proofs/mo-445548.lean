import OMAStatements.S_mo_445548
import Mathlib
open OMA.S_mo_445548
theorem OMA.solution : type_of% @OMA.S_mo_445548.main := by
  have h : crossing 4 4 0 ∈ figureEightWithCurl := by simp [figureEightWithCurl]
  refine ⟨4, 0, by decide, h, ?_⟩
  have hr := PresentedGroup.one_of_mem h
  simp [crossing, x, mul_assoc] at hr
  have he : mer 4 = mer 0 := mul_inv_eq_one.mp hr
  rw [he, ← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk']
  apply Subgroup.normalClosure_eq_bot_iff.mpr
  simp [mul_assoc]
