import OMAStatements.S_mo_456047
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456047.main) := by
  intro h
  obtain ⟨hl, -, -⟩ := h 0
  have := hl
  have T : (OMA.S_mo_456047.LindelofHausdorff (0 : Cardinal))ᵒᵖ := ⊤_ _
  have hp := T.unop.property
  obtain ⟨s, hs, -⟩ := hp.1 (ι := PUnit) (fun _ => Set.univ) (fun _ => isOpen_univ)
    (by intro x _; exact Set.mem_iUnion.2 ⟨PUnit.unit, trivial⟩)
  exact absurd hs (not_lt_of_ge zero_le)
