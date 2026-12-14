import OMAStatements.S_mo_409060
import Mathlib
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_409060.main := by
  exact ⟨⟨grpTypeEquivalenceGrp, NatIso.ofComponents (fun A => Iso.refl _) (by intros; rfl)⟩⟩
