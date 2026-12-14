import OMAStatements.S_mo_445443
import Mathlib

open OMA.S_mo_445443


theorem OMA.solution : type_of% @OMA.S_mo_445443.main := by
  intro X Y Z _ _ _ f g h hf hg hh
  have e := hh.comp (hf.prodMap hg)
  exact ⟨e, isCompact_range e.continuous⟩
