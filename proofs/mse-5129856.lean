import OMAStatements.S_mse_5129856
open Finset

theorem OMA.solution : type_of% @OMA.S_mse_5129856.main := by
  intro h
  unfold OMA.S_mse_5129856.count
  have key : (univ.filter (@OMA.S_mse_5129856.collides h)) =
      ((univ : Finset (Fin h → Bool)) ×ˢ ({(false,false),(true,true)} : Finset (Bool × Bool))) ∪
      (({fun _ => false} : Finset (Fin h → Bool)) ×ˢ ({(false,true),(true,false)} : Finset (Bool × Bool))) := by
    ext ⟨f, x, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_product,
      mem_insert, mem_singleton, Prod.mk.injEq]
    unfold OMA.S_mse_5129856.collides OMA.S_mse_5129856.bit
    constructor
    · intro hc
      cases x <;> cases y <;> simp at hc ⊢
      · funext i
        exact hc i
      · funext i
        exact hc i
    · rintro (hxy | ⟨hf, hxy⟩)
      · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · subst hf
        simp
  rw [key, card_union_of_disjoint]
  · simp [card_product]
  · rw [disjoint_product]
    right
    decide
