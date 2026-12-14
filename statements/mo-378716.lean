import Mathlib

/-!
# A contradiction caused by the Kähler identity and the formal adjoint relation

Source: https://mathoverflow.net/questions/378716
Credit: @marcusbuffett

For the positive line bundle in the question, the computation correctly
gives `Λ η = 0`. The multiplication operator `L` need not preserve
harmonicity. We encode the identities on the common domain of the
operators, using conjugate-linearity in the first inner product argument.
The Laplacian applied to `L η` is the curvature term; thus
the same argument cannot be applied to `L η` without checking that term.
-/

open scoped InnerProductSpace

namespace OMA.S_mo_378716

theorem main :
    ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      (L Λ d dStar D DStar : E →ₗ[ℂ] E) (η : E),
    (∀ x y, ⟪x, L y⟫_ℂ = ⟪Λ x, y⟫_ℂ) →
    (∀ x y, ⟪x, d y⟫_ℂ = ⟪dStar x, y⟫_ℂ) →
    (∀ x y, ⟪x, D y⟫_ℂ = ⟪DStar x, y⟫_ℂ) →
    (∀ x, d (L x) = L (d x)) →
    (∀ x, Λ (d x) - d (Λ x) = -Complex.I • DStar x) →
    d η = 0 → dStar η = 0 →
    L (Λ η) = (Complex.I / (2 * (Real.pi : ℂ))) • (D (d (Λ η)) + d (D (Λ η))) →
    Λ η = 0 ∧ DStar η = 0 ∧
      d (dStar (L η)) + dStar (d (L η)) = Complex.I • (D (d η) + d (D η)) := by
  sorry

end OMA.S_mo_378716
