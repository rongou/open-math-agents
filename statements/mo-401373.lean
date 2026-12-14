import Mathlib.RingTheory.Bialgebra.Basic

/-!
# Is there a recognition principle for $\mathbb{E}_{\infty}$-spaces with zero?

Source: https://mathoverflow.net/questions/401373 (comment by the question author).
Credit: @yhay81

In the comments discussing group objects and Hopf monoids in non-Cartesian monoidal categories,
the author notes that antipodes in a bimonoid / bialgebra are unique if they exist (so having an
antipode is a property rather than extra structure).

We state uniqueness of antipodes for any bialgebra `H` over a commutative ring `R`: if
`S₁, S₂ : H →ₗ[R] H` satisfy the left and right antipode identities respectively
(`μ ∘ (S₁ ⊗ id) ∘ Δ = η ∘ ε` and `μ ∘ (id ⊗ S₂) ∘ Δ = η ∘ ε`), then `S₁ = S₂`.

Not stated here: `𝔼_∞`-spaces with zero, May's recognition principle, or comonoids in pointed
sets.
-/

namespace OMA.S_mo_401373

/-- In any bialgebra `H` over a commutative ring `R`, any left antipode `S₁` and right antipode
`S₂` are equal (in particular, the antipode is unique if it exists). -/
theorem main :
    ∀ (R : Type) [CommRing R] (H : Type) [Ring H] [Bialgebra R H]
      (S₁ S₂ : H →ₗ[R] H),
      LinearMap.mul' R H ∘ₗ TensorProduct.map S₁ LinearMap.id ∘ₗ Coalgebra.comul =
        Algebra.linearMap R H ∘ₗ Coalgebra.counit →
      LinearMap.mul' R H ∘ₗ TensorProduct.map LinearMap.id S₂ ∘ₗ Coalgebra.comul =
        Algebra.linearMap R H ∘ₗ Coalgebra.counit →
      S₁ = S₂ := by
  sorry

end OMA.S_mo_401373
