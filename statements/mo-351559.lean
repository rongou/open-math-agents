import Mathlib

/-!
# Very basic question about category theory

Source: https://mathoverflow.net/questions/351559
Credit: @marcusbuffett
-/

namespace OMA.S_mo_351559

open scoped BigOperators

open CategoryTheory MonoidalCategory

/-- The representatives of isomorphism classes form a symmetric monoidal
skeleton, with the tensor product induced on classes. -/
theorem main : ∀ (C : Type*) [Category C] [MonoidalCategory C] [SymmetricCategory C],
    ∃ S : SymmetricCategory (Skeleton C),
      letI := S
      Nonempty (skeletonEquivalence C).functor.Braided ∧ Skeletal (Skeleton C) ∧
        (∀ X Y : C, toSkeleton (X ⊗ Y) = toSkeleton X ⊗ toSkeleton Y) ∧
        toSkeleton (𝟙_ C) = 𝟙_ (Skeleton C) := by
  sorry

end OMA.S_mo_351559
