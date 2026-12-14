import Mathlib
/-! # GAGA for moduli problems
https://mathoverflow.net/questions/263348

For a test-category functor `A` (in particular analytification on algebraic test
spaces), the presheaf represented by `A.obj X` has the left Kan extension
universal property for the moduli presheaf along `A.op`.
-/
namespace OMA.S_mo_263348
open CategoryTheory
universe v u w
theorem main : ∀ {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
    (A : C ⥤ D) (F : Cᵒᵖ ⥤ Type v) (X : C) (e : F ≅ yoneda.obj X),
    ∃ η : F ⟶ A.op ⋙ yoneda.obj (A.obj X), ∀ G : Dᵒᵖ ⥤ Type v,
      Function.Bijective (fun φ : yoneda.obj (A.obj X) ⟶ G => η ≫ Functor.whiskerLeft A.op φ) := by sorry
end OMA.S_mo_263348
