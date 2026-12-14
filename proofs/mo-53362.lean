import OMAStatements.S_mo_53362
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_53362.main := by
  intro K L₁ L₂ _ _ _ _ _ _ _
  refine ⟨⟨IsAlgClosure.equiv K L₁ L₂⟩, fun φ ψ => ⟨φ.symm.trans ψ, fun σ => ?_⟩⟩
  ext x
  simp [OMA.S_mo_53362.conjAut, AlgEquiv.mul_apply]
