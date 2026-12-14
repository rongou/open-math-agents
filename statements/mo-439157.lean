import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Basic

/-! # The Brauer group of the function field of a proper curve
Source: https://mathoverflow.net/questions/439157
Credit: @yhay81

As explained in the comments, the isomorphism `H²(k, k̄(X)*) ≃ Br(k(X))` for
any smooth proper geometrically connected curve `X / k` comes from the
Hochschild-Serre spectral sequence
`E₂^{p,q} = H^p(k, H^q(k̄(X), G_m)) ⟹ H^{p+q}(k(X), G_m)`:
1. Since `k̄(X)` is a field, every nonzero ideal of any field `F` is principal
   (in fact equals `⊤`), so `Pic(k̄(X)) = H¹(k̄(X), G_m) = 0` (giving
   `E₂^{0,1} = E₂^{1,1} = 0`), and Tsen's theorem gives `E₂^{0,2} = 0`.
2. In any first-quadrant cohomological spectral sequence converging to an
   abelian group `H²` (filtered as `⊤ = F⁰ ≥ F¹ ≥ F² ≥ F³ = ⊥` with graded
   pieces `F^p / F^{p+1} ≃ₗ[ℤ] E_∞^{p,2-p}` and `E_∞^{2,0} ≃ₗ[ℤ] E₂^{2,0} / im(d₂)`
   for `d₂ : E₂^{0,1} → E₂^{2,0}`), if `E₂^{0,1} = 0`, `E_∞^{1,1} = 0`, and
   `E_∞^{0,2} = 0`, then the edge inflation map `E₂^{2,0} → H²` is an
   isomorphism.
-/
namespace OMA.S_mo_439157

theorem main :
    (∀ (F : Type) [Field F] (I : Ideal F), I ≠ ⊥ → I = ⊤) ∧
    (∀ (H E₂₀ E₀₁ E₁₁ E₀₂ : Type)
      [AddCommGroup H] [AddCommGroup E₂₀] [AddCommGroup E₀₁]
      [AddCommGroup E₁₁] [AddCommGroup E₀₂]
      (F₁ F₂ : Submodule ℤ H),
      F₂ ≤ F₁ →
      ∀ (d₂ : E₀₁ →ₗ[ℤ] E₂₀)
        (e₀₂ : (H ⧸ F₁) ≃ₗ[ℤ] E₀₂)
        (e₁₁ : (F₁ ⧸ F₂.comap F₁.subtype) ≃ₗ[ℤ] E₁₁)
        (e₂₀ : (E₂₀ ⧸ LinearMap.range d₂) ≃ₗ[ℤ] F₂),
        Subsingleton E₀₁ → Subsingleton E₁₁ → Subsingleton E₀₂ →
        Function.Bijective
          (F₂.subtype.comp (e₂₀.toLinearMap.comp (Submodule.mkQ (LinearMap.range d₂))))) := by
  sorry

end OMA.S_mo_439157
