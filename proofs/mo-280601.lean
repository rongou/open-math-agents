import OMAStatements.S_mo_280601
import Mathlib
open OMA.S_mo_280601
theorem OMA.solution : type_of% @OMA.S_mo_280601.main := by
  intro s hs h3
  have hs' : s ≠ 0 := hs.ne'
  refine ⟨?_, ?_⟩
  · rintro ⟨_|_, _|_⟩ <;> simp [p, Fin.sum_univ_three] <;> field_simp <;> linarith
  · rintro ⟨_|_, _|_⟩ ⟨_|_, _|_⟩ h <;> simp [p, Fin.sum_univ_three] at h ⊢ <;> field_simp <;> linarith
