import OMAStatements.S_mo_407264
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_407264.main := by
  intro h l
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨-z, ?_⟩
    unfold OMA.S_mo_407264.objective
    push_cast
    ring_nf
  · rintro ⟨z, rfl⟩
    refine ⟨-z, ?_⟩
    unfold OMA.S_mo_407264.objective
    push_cast
    ring_nf
