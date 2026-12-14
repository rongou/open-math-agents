import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Tensor Product of Rank-One Free Modules Is Rank-One Free

Source: https://mathoverflow.net/questions/135493 (comment by the question author).
In describing the extension of the tensor product on the 2-category `Alg` to 1- and
2-morphisms, the author states that the tensor product of rank-one free modules is a
rank-one free module.

Conventions: for a commutative ring `R`, a rank-one free `R`-module is an `R`-module `M`
admitting an `R`-linear isomorphism `M ≃ₗ[R] R` (`Nonempty (M ≃ₗ[R] R)`), and the tensor
product over `R` is `TensorProduct R M N` (`M ⊗[R] N`).

Credit: @yhay81

Not stated here: the composition and monoidal structure on `SesquiAlg` / `Alg`.
-/

open scoped TensorProduct

namespace OMA.S_mo_135493

/-- Over any commutative ring `R`, the tensor product of two rank-one free `R`-modules is
a rank-one free `R`-module. -/
theorem main :
    ∀ (R M N : Type) [CommRing R] [AddCommGroup M] [AddCommGroup N]
      [Module R M] [Module R N],
      Nonempty (M ≃ₗ[R] R) → Nonempty (N ≃ₗ[R] R) → Nonempty ((M ⊗[R] N) ≃ₗ[R] R) := by
  sorry

end OMA.S_mo_135493
