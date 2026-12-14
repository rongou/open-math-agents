import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range

/-!
# Construction of Kodaira-Spencer-map

Source: https://mathoverflow.net/questions/74500 (comment on the question: for a ring homomorphism
`A → B`, an exact sequence of `B`-modules remains exact when viewed as a sequence of `A`-modules
by restriction of scalars).
Credit: @yhay81

For commutative rings `A, B` with `[Algebra A B]` (modeling a ring homomorphism `A → B`),
`B`-modules `M₁, M₂, M₃` with compatible `A`-module structures (`[IsScalarTower A B Mᵢ]`), and
`B`-linear maps `α : M₁ →ₗ[B] M₂` and `β : M₂ →ₗ[B] M₃`, we state that restriction of scalars
`LinearMap.restrictScalars A` preserves exactness (`LinearMap.range α = LinearMap.ker β`),
injectivity, and surjectivity.

Not stated here: the pushforward of sheaves along `D × X → X` and the construction of the
Kodaira-Spencer map in the question body.
-/

namespace OMA.S_mo_74500

theorem main :
    ∀ (A B M₁ M₂ M₃ : Type) [CommRing A] [CommRing B] [Algebra A B]
      [AddCommGroup M₁] [Module A M₁] [Module B M₁] [IsScalarTower A B M₁]
      [AddCommGroup M₂] [Module A M₂] [Module B M₂] [IsScalarTower A B M₂]
      [AddCommGroup M₃] [Module A M₃] [Module B M₃] [IsScalarTower A B M₃]
      (α : M₁ →ₗ[B] M₂) (β : M₂ →ₗ[B] M₃),
      (LinearMap.range α = LinearMap.ker β →
        LinearMap.range (α.restrictScalars A) = LinearMap.ker (β.restrictScalars A)) ∧
      (Function.Injective α → Function.Injective (α.restrictScalars A)) ∧
      (Function.Surjective β → Function.Surjective (β.restrictScalars A)) := by
  sorry

end OMA.S_mo_74500
