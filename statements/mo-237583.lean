import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Strong monoidality of `A ⊗_k -` lands in `A`-modules, not `k`-vector spaces

Source: https://mathoverflow.net/questions/237583

Credit: @yhay81

In studying Deligne's theorem on Tannakian categories, the asker asks why the functor
`A ⊗ -` is strong monoidal, writing the chain of isomorphisms
`A ⊗ (X ⊗ Y) ≃ A^{dim X dim Y} ≃ A^{dim X} ⊗ A^{dim Y} ≃ (A ⊗ X) ⊗ (A ⊗ Y)`.

As explained in the comments (accepted by the asker), `A ⊗_k -` is NOT strong monoidal
as an endofunctor of `k`-vector spaces (the second isomorphism fails for dimension reasons
whenever `dim_k A ≥ 2`, since `(dim A)^2 ≠ dim A`), and instead IS strong monoidal as a
functor into `A`-modules via the tensor product over `A`:
`A ⊗_k (X ⊗_k Y) ≃ₗ[A] (A ⊗_k X) ⊗_A (A ⊗_k Y)`.

We prove both halves:
1. For any field `k`, finite-dimensional commutative `k`-algebra `A` with `2 ≤ finrank k A`,
   and nonzero finite-dimensional `k`-vector spaces `X, Y`, there is NO `k`-linear
   isomorphism `(A ⊗[k] X) ⊗[k] (A ⊗[k] Y) ≃ₗ[k] A ⊗[k] (X ⊗[k] Y)`.
2. For any commutative ring `k`, commutative `k`-algebra `A`, and `k`-modules `X, Y`,
   there is a canonical `A`-linear isomorphism
   `A ⊗[k] (X ⊗[k] Y) ≃ₗ[A] (A ⊗[k] X) ⊗[A] (A ⊗[k] Y)` sending
   `a ⊗ₜ (x ⊗ₜ y) ↦ (a ⊗ₜ x) ⊗ₜ (1 ⊗ₜ y)`.
-/

namespace OMA.S_mo_237583

open scoped TensorProduct

theorem main :
    (∀ (k : Type) [Field k] (A : Type) [CommRing A] [Algebra k A] [Module.Finite k A]
        (X Y : Type) [AddCommGroup X] [Module k X] [Module.Finite k X]
        [AddCommGroup Y] [Module k Y] [Module.Finite k Y],
        2 ≤ Module.finrank k A → 0 < Module.finrank k X → 0 < Module.finrank k Y →
        IsEmpty (((A ⊗[k] X) ⊗[k] (A ⊗[k] Y)) ≃ₗ[k] (A ⊗[k] (X ⊗[k] Y)))) ∧
    (∀ (k : Type) [CommRing k] (A : Type) [CommRing A] [Algebra k A]
        (X Y : Type) [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y],
        ∃ e : A ⊗[k] (X ⊗[k] Y) ≃ₗ[A] (A ⊗[k] X) ⊗[A] (A ⊗[k] Y),
          ∀ (a : A) (x : X) (y : Y), e (a ⊗ₜ[k] (x ⊗ₜ[k] y)) = (a ⊗ₜ[k] x) ⊗ₜ[A] ((1 : A) ⊗ₜ[k] y)) := by
  sorry

end OMA.S_mo_237583
