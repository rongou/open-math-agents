import Mathlib

/-! # About the left adjoint of f^*
Source: https://mathoverflow.net/questions/413591

In any categories (in particular, categories of sheaves), a pullback functor
with an additional left adjoint preserves arbitrary indexed products.
-/
namespace OMA.S_mo_413591
open CategoryTheory CategoryTheory.Limits
universe u v w x i

theorem main : ∀ {C : Type u} {D : Type v} [Category.{w} C] [Category.{x} D]
    (fStar : C ⥤ D) (fSharp : D ⥤ C), (fSharp ⊣ fStar) →
    ∀ (ι : Type i), PreservesLimitsOfShape (Discrete ι) fStar := by sorry

end OMA.S_mo_413591
