import Mathlib

/-!
# Invertible 1-morphisms in a bicategory

Adrien Brochier, David Jordan, Pavel Safronov, and Noah Snyder,
*Invertible braided tensor categories*, Lemma 2.24.
https://arxiv.org/abs/2003.13812

A 1-morphism in an arbitrary bicategory is invertible precisely when it has
a right adjoint whose adjunction unit and counit are invertible 2-morphisms.
Invertibility on the left is expressed by the existence of a two-sided
inverse up to 2-isomorphism.
-/

namespace OMA.S_arxiv_2003_13812

open CategoryTheory

universe w v u

theorem main : ∀ {B : Type u} [Bicategory.{w, v} B] {x y : B} (f : x ⟶ y),
    (∃ g : y ⟶ x, Nonempty (𝟙 x ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 y)) ↔
      (∃ (g : y ⟶ x) (adj : Bicategory.Adjunction f g),
        IsIso adj.unit ∧ IsIso adj.counit) := by
  sorry

end OMA.S_arxiv_2003_13812
