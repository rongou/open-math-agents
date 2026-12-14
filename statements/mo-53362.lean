import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Uniqueness of algebraic closure up to isomorphism and Galois group up to inner automorphism

Source: https://mathoverflow.net/questions/53362 (comment on the question:
"an algebraic closure of the rationals is only well-defined up to isomorphism,
not up to unique isomorphism, so the Galois group is only defined up to inner
automorphism").

For any field `K` and any two algebraic closures `L₁, L₂` of `K`
(`[IsAlgClosure K L₁] [IsAlgClosure K L₂]`):
1. there exists a `K`-algebra isomorphism `L₁ ≃ₐ[K] L₂`;
2. for any two `K`-algebra isomorphisms `φ, ψ : L₁ ≃ₐ[K] L₂`, the induced
   group isomorphisms `conjAut φ, conjAut ψ : (L₁ ≃ₐ[K] L₁) ≃* (L₂ ≃ₐ[K] L₂)`
   sending `σ ↦ φ ∘ σ ∘ φ⁻¹` differ by conjugation by the `K`-automorphism
   `g := φ.symm.trans ψ : L₂ ≃ₐ[K] L₂`, i.e.,
   `∀ σ : L₁ ≃ₐ[K] L₁, conjAut ψ σ = g * conjAut φ σ * g⁻¹`.

Credit: @yhay81

Not stated: dessins d'enfants, Belyi's theorem, or Grothendieck-Teichmüller
theory for `Gal(ℚ̄/ℚ)`.
-/

namespace OMA.S_mo_53362

/-- The group isomorphism `(L₁ ≃ₐ[K] L₁) ≃* (L₂ ≃ₐ[K] L₂)` induced by
conjugation along a `K`-algebra isomorphism `φ : L₁ ≃ₐ[K] L₂`. -/
def conjAut {K L₁ L₂ : Type} [Field K] [Field L₁] [Field L₂]
    [Algebra K L₁] [Algebra K L₂] (φ : L₁ ≃ₐ[K] L₂) :
    (L₁ ≃ₐ[K] L₁) ≃* (L₂ ≃ₐ[K] L₂) where
  toFun σ := φ.symm.trans (σ.trans φ)
  invFun τ := φ.trans (τ.trans φ.symm)
  left_inv σ := by ext x; simp
  right_inv τ := by ext x; simp
  map_mul' σ₁ σ₂ := by ext x; simp

/-- Any two algebraic closures of `K` are `K`-isomorphic, and any two such
isomorphisms induce maps between the absolute Galois groups that differ by an
inner automorphism. -/
theorem main :
    ∀ (K L₁ L₂ : Type) [Field K] [Field L₁] [Field L₂]
      [Algebra K L₁] [Algebra K L₂] [IsAlgClosure K L₁] [IsAlgClosure K L₂],
      Nonempty (L₁ ≃ₐ[K] L₂) ∧
      ∀ (φ ψ : L₁ ≃ₐ[K] L₂),
        ∃ g : L₂ ≃ₐ[K] L₂, ∀ σ : L₁ ≃ₐ[K] L₁,
          conjAut ψ σ = g * conjAut φ σ * g⁻¹ := by
  sorry

end OMA.S_mo_53362
