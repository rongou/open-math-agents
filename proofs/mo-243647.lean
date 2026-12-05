import OMAStatements.S_mo_243647
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_243647.main := by
  refine ⟨?_, ?_⟩
  · intro C _ R B l r _
    constructor
    · intro h
      exact h _ (pullback.fst r l) (pullback.snd r l) pullback.condition
    · rintro ⟨z, hz1, hz2⟩ T x y hxy
      refine ⟨pullback.lift x y hxy ≫ z, ?_, ?_⟩
      · rw [Category.assoc, hz1, ← Category.assoc, pullback.lift_fst]
      · rw [Category.assoc, hz2, ← Category.assoc, pullback.lift_snd]
  · intro R B l r
    rw [CategoryTheory.ofHom_epi_iff_surjective]
    constructor
    · intro h a b
      obtain ⟨x | x, hx⟩ := h (a, b)
      · simp only [Sum.elim_inl, Prod.mk.injEq] at hx
        exact Or.inl ⟨x, hx.1, hx.2⟩
      · simp only [Sum.elim_inr, Prod.mk.injEq] at hx
        exact Or.inr ⟨x, hx.2, hx.1⟩
    · rintro h ⟨a, b⟩
      rcases h a b with ⟨x, h1, h2⟩ | ⟨x, h1, h2⟩
      · exact ⟨Sum.inl x, by simp [h1, h2]⟩
      · exact ⟨Sum.inr x, by simp [h1, h2]⟩
