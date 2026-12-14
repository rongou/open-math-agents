import OMAStatements.S_mo_509860
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_509860.main := by
  refine ⟨fun _ => 0, ?_⟩
  intro n N _ _ _ _ _ _ f g _ _ _ _
  refine ⟨Prod.snd, Prod.snd, contDiff_snd, contDiff_snd, fun t x => ⟨rfl, rfl⟩,
    fun x => rfl, fun p => ?_⟩
  ext i
  exact Fin.elim0 i
