import Mathlib
/-!
# Coefficient constraints from zero divergence
For a polynomial vector field in three variables, vanishing divergence is
exactly equivalent to the coefficient identities obtained by differentiating
each component. These identities are the finite-jet form of the divergence
constraints on the analytic coefficients in the question; they do not assert
rapid decay.
Source: https://mathoverflow.net/questions/368982
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_368982

open MvPolynomial Finsupp

theorem main : ∀ p q r : MvPolynomial (Fin 3) ℝ,
  pderiv 0 p + pderiv 1 q + pderiv 2 r = 0 ↔
  ∀ m : Fin 3 →₀ ℕ,
    coeff (m + single 0 1) p * (m 0 + 1) +
    coeff (m + single 1 1) q * (m 1 + 1) +
    coeff (m + single 2 1) r * (m 2 + 1) = 0 := by sorry
end OMA.S_mo_368982