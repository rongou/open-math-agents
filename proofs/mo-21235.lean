import OMAStatements.S_mo_21235
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_21235.main := by
  intro E H M _ _ _ _ _ I _
  exact ⟨inferInstance, fun x => ⟨rfl, rfl, fun z => rfl⟩⟩
