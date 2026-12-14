import OMAStatements.S_mo_157564
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_157564.main := by
  intro a σ h
  exact ⟨(σ.summable_iff (f := a)).2 h.of_norm, σ.tsum_eq a⟩
