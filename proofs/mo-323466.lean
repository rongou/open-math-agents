import OMAStatements.S_mo_323466
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_323466
open AlgebraicGeometry CategoryTheory

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_323466.main) := by
  intro h
  obtain ⟨C, hC, -, -⟩ := h ℚ (Spec (CommRingCat.of ℚ)) (𝟙 _) inferInstance inferInstance
    (Or.inl inferInstance) Set.univ isOpen_univ dense_univ 0
  obtain ⟨-, hCi, ⟨D, -, hDi, hDC⟩, -⟩ := hC
  obtain ⟨p, hp⟩ := hDi.nonempty
  obtain ⟨x, -, hxD⟩ := Set.exists_of_ssubset hDC
  exact hxD (Subsingleton.elim p x ▸ hp)

end OMA.S_mo_323466

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323466.main) := OMA.S_mo_323466.disproof_aux
