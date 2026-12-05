import OMAStatements.S_mo_188687
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_188687.main := by
  intro A B C D _ _ _ _ Gₗ G Fₗ F K H adjG adjF _ _ _ _ θ b
  haveI h1 : IsIso adjG.unit := inferInstance
  haveI h2 : IsIso adjF.counit := inferInstance
  haveI h3 : IsIso (adjG.unit.app b) := inferInstance
  haveI h4 : IsIso (adjF.counit.app (K.obj (Gₗ.obj b))) := inferInstance
  infer_instance
