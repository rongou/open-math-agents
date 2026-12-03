import OMAStatements.S_mo_139922
import Mathlib
open OMA.S_mo_139922 Ordinal
theorem OMA.solution : type_of% @OMA.S_mo_139922.main := by
  constructor
  · rw [pow_two, ← Ordinal.type_nat_lt]
    rfl
  · intro i j k l
    constructor
    · intro h
      have hs : grid i j < grid i (j+1) := Prod.Lex.right _ (by omega)
      have hn := h.2 hs
      have ht := h.1
      change Prod.Lex (· < ·) (· < ·) (i,j) (k,l) at ht
      cases ht with
      | left _ _ hk => exact False.elim (hn (Prod.Lex.left _ _ hk))
      | right _ hj =>
        refine ⟨rfl, ?_⟩
        by_contra hh
        exact hn (Prod.Lex.right _ (by omega))
    · rintro ⟨hk,hl⟩
      subst k
      subst l
      refine ⟨Prod.Lex.right _ (by omega), ?_⟩
      rintro ⟨a,b⟩ h₁ h₂
      change Prod.Lex (· < ·) (· < ·) (i,j) (a,b) at h₁
      change Prod.Lex (· < ·) (· < ·) (a,b) (i,j+1) at h₂
      cases h₁ <;> cases h₂ <;> omega
