import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.LinearAlgebra.Prod

/-!
# Maximal common submodule extension in a product of Noetherian modules

Source: https://mathoverflow.net/questions/327592 (question body and third comment).

The question states that for Noetherian modules `M₁, M₂` containing a common submodule `N` via
injections `i₁ : N → M₁` and `i₂ : N → M₂`, there exists a maximal submodule `K` extending `N`
and embedding in both `M₁` and `M₂`, by Noetherianity. The third comment reformulates this inside
`W = M₁ × M₂` with `X = {(i₁ n, i₂ n) | n ∈ N}`, `Y = M₁ × 0`, and `Z = 0 × M₂` as finding a
submodule `K ≤ M₁ × M₂` maximal among those satisfying `X ≤ K`, `K ⊓ Y = ⊥`, and `K ⊓ Z = ⊥`.

Credit: @yhay81

Not stated: the main question asking for an algorithm to compute a presentation of such a
maximal submodule `K` from presentations of `N, M₁, M₂`.
-/

namespace OMA.S_mo_327592

/-- For Noetherian `R`-modules `M₁, M₂` and injective `R`-linear maps `i₁ : N →ₗ[R] M₁`,
`i₂ : N →ₗ[R] M₂`, the family of submodules `K ≤ M₁ × M₂` containing `range (i₁.prod i₂)` and
meeting both `⊤ × ⊥` and `⊥ × ⊤` trivially has a maximal element. -/
theorem main :
    ∀ {R N M₁ M₂ : Type} [Ring R]
      [AddCommGroup N] [Module R N]
      [AddCommGroup M₁] [Module R M₁] [IsNoetherian R M₁]
      [AddCommGroup M₂] [Module R M₂] [IsNoetherian R M₂]
      (i₁ : N →ₗ[R] M₁) (i₂ : N →ₗ[R] M₂),
      Function.Injective i₁ → Function.Injective i₂ →
      ∃ K : Submodule R (M₁ × M₂),
        Maximal (fun L : Submodule R (M₁ × M₂) =>
          LinearMap.range (i₁.prod i₂) ≤ L ∧
          L ⊓ Submodule.prod ⊤ ⊥ = ⊥ ∧
          L ⊓ Submodule.prod ⊥ ⊤ = ⊥) K := by
  sorry

end OMA.S_mo_327592
