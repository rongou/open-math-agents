import Mathlib

namespace OMA.S_mo_331472

noncomputable def divisorPolynomial {n : ℕ} (z : Fin n → ℂ) : Polynomial ℂ :=
  ∏ i, (Polynomial.X - Polynomial.C (z i))

/-- On the affine chart of the question's configuration space, the monic
    polynomial built from the points is independent of their ordering and
    its zero set consists exactly of those points. The projective quotient,
    points at infinity and the PGL₂ action are not formalized here.
    Source: https://mathoverflow.net/questions/331472
    Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (n : ℕ) (z : Fin n → ℂ),
    (divisorPolynomial z).Monic ∧
    (∀ σ : Equiv.Perm (Fin n), divisorPolynomial (z ∘ σ) = divisorPolynomial z) ∧
    (∀ t : ℂ, (divisorPolynomial z).eval t = 0 ↔ ∃ i, t = z i) := by
  sorry

end OMA.S_mo_331472