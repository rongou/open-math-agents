import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Ring.Defs

/-! # Braverman-Kazhdan / Sakellaridis normalized intertwining operator formula
Source: https://mathoverflow.net/questions/496110
Credit: @yhay81

As explained in the answer, the formula expressing the normalized intertwining
operator `F_w` as `T_w` multiplied by the product of rank-1 factors `c(α, χ)`
over the inversion set `N(w) = {α > 0 | w α < 0}` reduces immediately to the
simple reflections `s ∈ S`:
1. Given the length-additive Coxeter cocycle law
   `N(w₁ * w₂) = N(w₂) ⊔ w₂⁻¹ • N(w₁)` when `l(w₁ * w₂) = l(w₁) + l(w₂)`,
   `W`-equivariance of `c(α, χ)`, and length-additivity + intertwining of `T_w`,
   the normalized operators `F'_w(f) := T_w ((∏ α ∈ N w, c α ·) * f)` satisfy
   `F'_{w₁ * w₂} = F'_{w₁} ∘ F'_{w₂}` whenever `l(w₁ * w₂) = l(w₁) + l(w₂)`.
2. Consequently, any length-additive family `F_w` with `F_1 = id` that agrees
   with `F'_s` on all simple reflections `s ∈ S` equals `F'_w` for all `w ∈ W`.
-/
namespace OMA.S_mo_496110

def normOp {K W Φ X : Type} [CommRing K] [Group W]
    (N : W → Finset Φ) (c : Φ → X → K)
    (T : W → (X → K) → (X → K)) (w : W) (f : X → K) : X → K :=
  T w (fun χ => (∏ α ∈ N w, c α χ) * f χ)

theorem main :
    ∀ (K W Φ X : Type) [CommRing K] [Group W] [DecidableEq Φ]
      [MulAction W Φ] [MulAction W X]
      (l : W → ℕ) (S : Set W)
      (N : W → Finset Φ) (c : Φ → X → K)
      (T : W → (X → K) → (X → K)),
      (∀ w : W, l w = 0 → w = 1) →
      (∀ s ∈ S, l s = 1) →
      (∀ w : W, 0 < l w → ∃ s ∈ S, ∃ w' : W, w = s * w' ∧ l w = 1 + l w') →
      N 1 = ∅ →
      (∀ w₁ w₂ : W, l (w₁ * w₂) = l w₁ + l w₂ →
        Disjoint (N w₂) ((N w₁).image (fun α => w₂⁻¹ • α)) ∧
        N (w₁ * w₂) = N w₂ ∪ (N w₁).image (fun α => w₂⁻¹ • α)) →
      (∀ (w : W) (α : Φ) (χ : X), c (w • α) (w • χ) = c α χ) →
      (∀ f : X → K, T 1 f = f) →
      (∀ w₁ w₂ : W, l (w₁ * w₂) = l w₁ + l w₂ → ∀ f : X → K, T (w₁ * w₂) f = T w₁ (T w₂ f)) →
      (∀ (w : W) (m f : X → K) (χ : X),
        m χ * T w f χ = T w (fun ψ => m (w • ψ) * f ψ) χ) →
      (∀ w₁ w₂ : W, l (w₁ * w₂) = l w₁ + l w₂ →
        ∀ f : X → K, normOp N c T (w₁ * w₂) f = normOp N c T w₁ (normOp N c T w₂ f)) ∧
      (∀ (F : W → (X → K) → (X → K)),
        (∀ f : X → K, F 1 f = f) →
        (∀ w₁ w₂ : W, l (w₁ * w₂) = l w₁ + l w₂ → ∀ f : X → K, F (w₁ * w₂) f = F w₁ (F w₂ f)) →
        (∀ s ∈ S, ∀ f : X → K, F s f = normOp N c T s f) →
        ∀ (w : W) (f : X → K), F w f = normOp N c T w f) := by
  sorry

end OMA.S_mo_496110
