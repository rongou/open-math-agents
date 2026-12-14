import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Product of automorphism groups embeds into automorphisms of the tensor product

Source: https://mathoverflow.net/questions/443284 (comment on the question).

In discussing the Tits construction of `D₆` from algebras `(A₁, σ₁)` and `(A₃, σ₃)`, the
comment notes that the product of the two automorphism groups embeds as a subgroup of the
automorphism group of the tensor product `A₁ ⊗ A₃`. We state the underlying algebra fact for
any field `k` and nontrivial `k`-algebras `A₁, A₂`: sending `(φ₁, φ₂)` to
`Algebra.TensorProduct.congr φ₁ φ₂` defines an injective group homomorphism
`((A₁ ≃ₐ[k] A₁) × (A₂ ≃ₐ[k] A₂)) →* ((A₁ ⊗[k] A₂) ≃ₐ[k] (A₁ ⊗[k] A₂))`.

Credit: @yhay81

Not stated here: symplectic involutions, Tits constructions of algebraic groups of types `D₆`
and `E₇`, or anisotropy of twisted groups.
-/

namespace OMA.S_mo_443284

open scoped TensorProduct

theorem main :
    ∀ (k A₁ A₂ : Type) [Field k] [Ring A₁] [Algebra k A₁] [Nontrivial A₁]
      [Ring A₂] [Algebra k A₂] [Nontrivial A₂],
      ∃ Φ : ((A₁ ≃ₐ[k] A₁) × (A₂ ≃ₐ[k] A₂)) →* ((A₁ ⊗[k] A₂) ≃ₐ[k] (A₁ ⊗[k] A₂)),
        Function.Injective Φ ∧
        ∀ (φ₁ : A₁ ≃ₐ[k] A₁) (φ₂ : A₂ ≃ₐ[k] A₂),
          Φ (φ₁, φ₂) = Algebra.TensorProduct.congr φ₁ φ₂ := by
  sorry

end OMA.S_mo_443284
