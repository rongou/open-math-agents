import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Tensor-Hom adjunction for abelian groups

Source: https://mathoverflow.net/questions/402192 (question body).

The question recalls that the tensor product `A ⊗_ℤ B` of abelian groups is characterized by
the natural bijection `Hom_Ab(A ⊗_ℤ B, C) ≃ Hom_Ab(A, Hom_Ab(B, C))`.
Here `A, B, C` are `AddCommGroup`s, `TensorProduct ℤ A B` is their tensor product over `ℤ`,
and we construct the explicit equivalence `(TensorProduct ℤ A B →+ C) ≃ (A →+ (B →+ C))`
sending `φ` to `fun a => fun b => φ (a ⊗ₜ[ℤ] b)`.

Credit: @yhay81

Not stated: an explicit description of the tensor product `⊗_𝔽` of symmetric monoidal
categories or Picard groupoids.
-/

open scoped TensorProduct

namespace OMA.S_mo_402192

/-- Tensor-Hom adjunction for abelian groups: there is a bijection
`(A ⊗[ℤ] B →+ C) ≃ (A →+ (B →+ C))` sending `φ` to `(a, b) ↦ φ (a ⊗ₜ[ℤ] b)`. -/
theorem main :
    ∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C],
      ∃ e : (TensorProduct ℤ A B →+ C) ≃ (A →+ (B →+ C)),
        ∀ (φ : TensorProduct ℤ A B →+ C) (a : A) (b : B), e φ a b = φ (a ⊗ₜ[ℤ] b) := by
  sorry

end OMA.S_mo_402192
