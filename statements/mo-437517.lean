import Mathlib.Algebra.Lie.UniversalEnveloping

/-!
# Universal property of the universal enveloping algebra

Source: https://mathoverflow.net/questions/437517 (question body).

The question constructs an enveloping algebra as a quotient of the tensor algebra `T_K(L)` by
the relation `[x, y] - x ⊗ y + y ⊗ x` (and in characteristic `p`, the restricted relation
`x^[p] - x^p`). We formalize the universal property of the universal enveloping algebra
`UniversalEnvelopingAlgebra K L`: for any commutative ring `K`, `K`-Lie algebra `L`,
associative `K`-algebra `A`, and `K`-linear map `f : L →ₗ[K] A` satisfying
`f ⁅x, y⁆ = f x * f y - f y * f x`, there is a unique `K`-algebra homomorphism
`F : UniversalEnvelopingAlgebra K L →ₐ[K] A` such that `F (ι K x) = f x` for all `x : L`.

Credit: @yhay81

Not stated: the restricted enveloping algebra `u(A)` in characteristic `p`, its Hopf algebra
structure, or an explicit quiver-and-relations presentation of `u(A)`.
-/

namespace OMA.S_mo_437517

/-- Universal property of `UniversalEnvelopingAlgebra K L`: every `K`-linear map `f : L →ₗ[K] A`
into an associative `K`-algebra `A` satisfying `f ⁅x, y⁆ = f x * f y - f y * f x` extends
uniquely to a `K`-algebra homomorphism `UniversalEnvelopingAlgebra K L →ₐ[K] A`. -/
theorem main :
    ∀ (K L A : Type) [CommRing K] [LieRing L] [LieAlgebra K L] [Ring A] [Algebra K A]
      (f : L →ₗ[K] A),
      (∀ x y : L, f ⁅x, y⁆ = f x * f y - f y * f x) →
      ∃! F : UniversalEnvelopingAlgebra K L →ₐ[K] A,
        ∀ x : L, F (UniversalEnvelopingAlgebra.ι K x) = f x := by
  sorry

end OMA.S_mo_437517
