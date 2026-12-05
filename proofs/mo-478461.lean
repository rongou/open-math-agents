import OMAStatements.S_mo_478461
import Mathlib

open CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478461.main) := by
  intro h
  have h1 := h (SimplexCategory.mk 0) (SimplexCategory.mk 1) (SimplexCategory.mk 1)
    (SimplexCategory.mk 2)
    (SimplexCategory.const _ _ 0) (SimplexCategory.const _ _ 0)
    (SimplexCategory.const _ _ 0) (SimplexCategory.const _ _ 0) rfl
  obtain ⟨-, -, h3⟩ := h1.mp rfl
  have hm : Mono (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 2) 0) := by
    rw [SimplexCategory.mono_iff_injective]
    intro a b _
    exact @Subsingleton.elim (Fin 1) _ a b
  have h4 := h3 (SimplexCategory.mk 0) (SimplexCategory.const _ _ 0)
    (SimplexCategory.const _ _ 0) (SimplexCategory.const _ _ 0) hm rfl rfl
  have h5 := SimplexCategory.len_le_of_epi
    (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 2) 0)
  simp at h5
