import Mathlib

/-! Source: https://mathoverflow.net/questions/486023 -/

namespace OMA.S_mo_486023

open CategoryTheory Limits

/-- A variety is balanced exactly when amalgamating two copies of an
algebra over a proper subalgebra leaves some element with distinct images
in the two copies. The formulation applies to any monad on sets whose
algebra category has pushouts, as is the case for a finitary monad. -/
theorem main : ∀ (T : CategoryTheory.Monad (Type*))
    [HasPushouts (CategoryTheory.Monad.Algebra T)],
    Balanced (CategoryTheory.Monad.Algebra T) ↔
      ∀ {A B : CategoryTheory.Monad.Algebra T} (f : A ⟶ B),
        Function.Injective f.f → ¬ Function.Surjective f.f →
        ∃ b : B.A, (pushout.inl f f).f b ≠ (pushout.inr f f).f b := by sorry

end OMA.S_mo_486023
