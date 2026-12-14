import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# About exact sequences of vector bundles

Source: https://mathoverflow.net/questions/333186
Credit: @yhay81

The question asks why, for a short exact sequence of vector bundles
`0 → 𝒪_S → E → F → 0`, the complement `ℙ(E) \ ℙ(F) → S` is an affine morphism
(Comment [2]: the morphism to `S` is affine, because fiberwise each fiber
`ℙ(E_s) \ ℙ(F_s)` is an affine space modeled on the hyperplane `F_s`).

We formalize this fiberwise affine-complement bijection over any field `K`:
for any `K`-vector space `E`, any linear functional `α : E →ₗ[K] K` with a
splitting vector `e₀ : E` satisfying `α e₀ = 1` (so `ker α` is the hyperplane
`ℙ(ker α) ⊂ ℙ(E)`), the complement `{p : ℙ K E // α p.rep ≠ 0}` is in canonical
bijection with the affine space `LinearMap.ker α`.
-/

namespace OMA.S_mo_333186

theorem main :
    ∀ (K E : Type) [Field K] [AddCommGroup E] [Module K E]
      (α : E →ₗ[K] K) (e₀ : E),
      α e₀ = 1 →
      Nonempty (LinearMap.ker α ≃ {p : Projectivization K E // α p.rep ≠ 0}) := by
  sorry

end OMA.S_mo_333186
