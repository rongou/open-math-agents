import Mathlib

/-! # Area preserving diffeomorphisms of surfaces with only hyperbolic periodic points
Source: https://mathoverflow.net/questions/372602

On the boundaryless plane use the standard two-form ω(u,v)=u₁v₂-u₂v₁.
We give a smooth Hamiltonian flow (ω(velocity,v)=dH(v)) whose time-one
diffeomorphism has no positive periodic points, a stronger conclusion. -/
namespace OMA.S_mo_372602

theorem main :
    ∃ (H : ℝ × ℝ → ℝ) (Φ : ℝ → (ℝ × ℝ) → (ℝ × ℝ))
      (f : (ℝ × ℝ) → (ℝ × ℝ)),
      H = (fun p => p.2) ∧ Φ = (fun t p => (p.1 + t, p.2)) ∧ f = Φ 1 ∧
      (∀ p, Φ 0 p = p) ∧ (∀ s t p, Φ s (Φ t p) = Φ (s + t) p) ∧
      (∀ t, ContDiff ℝ ⊤ (Φ t)) ∧
      (∀ t p, ∃ u : ℝ × ℝ, HasDerivAt (fun s => Φ s p) u t ∧
        ∀ v : ℝ × ℝ, u.1*v.2 - u.2*v.1 = fderiv ℝ H (Φ t p) v) ∧
      (∀ p : ℝ × ℝ, ∀ n : ℕ, 0 < n → (f^[n]) p ≠ p) := by
  sorry

end OMA.S_mo_372602
