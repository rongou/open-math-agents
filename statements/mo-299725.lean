import Mathlib

namespace OMA.S_mo_299725

/-- Affine-line case of the algebraicity criterion for holomorphic maps:
if `f : ℂ → ℂ` is entire and `p : Polynomial ℂ` is non-constant (`1 ≤ p.natDegree`)
such that `f ∘ p.eval` is a polynomial, then `f` itself is a polynomial. -/
theorem main :
    ∀ (f : ℂ → ℂ) (p q : Polynomial ℂ),
      Differentiable ℂ f →
      1 ≤ p.natDegree →
      (∀ z : ℂ, f (p.eval z) = q.eval z) →
      ∃ r : Polynomial ℂ, ∀ z : ℂ, f z = r.eval z := by
  sorry

end OMA.S_mo_299725
