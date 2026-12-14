import Mathlib.Algebra.LinearRecurrence
import Mathlib.Analysis.Complex.Polynomial.Basic

/- MathOverflow 306489, mathstudent42 (2018).
https://mathoverflow.net/questions/306489

This formalizes the question's alternative request for a lower bound on the
nonzero monomial coefficients of an exponential-polynomial solution. The input
height includes both the recurrence coefficients and the initial values. A
nonzero constant characteristic coefficient expresses a recurrence of full
order with no zero characteristic root. Each root polynomial includes its
constant term and has degree below the multiplicity. With r the order, the
bound on a nonzero coefficient is 2^(-(H+1)(r+2)^6).

Asaf Steier directed this project. OpenAI Codex developed the formalization.
-/
open Polynomial
namespace OMA.S_mo_306489

theorem main : ∀ (E : LinearRecurrence ℚ), 0 < E.order →
    ∀ (u : ℕ → ℚ), E.IsSolution u → ∀ H : ℕ,
    (∀ i, (E.coeffs i).num.natAbs ≤ 2^H) → (∀ i, (E.coeffs i).den ≤ 2^H) →
    (∀ i : Fin E.order, (u i.val).num.natAbs ≤ 2^H) →
    (∀ i : Fin E.order, (u i.val).den ≤ 2^H) → E.charPoly.coeff 0 ≠ 0 →
    let F := E.charPoly.map (Rat.castHom ℂ)
    ∃ P : ℂ → Polynomial ℂ,
      (∀ n : ℕ, (u n : ℂ) = ∑ z ∈ F.roots.toFinset, (P z).eval (n : ℂ)*z^n) ∧
      (∀ z ∈ F.roots.toFinset, (P z).natDegree < rootMultiplicity z F) ∧
      (∀ z ∈ F.roots.toFinset, ∀ j : ℕ, (P z).coeff j ≠ 0 →
        1 ≤ ‖(P z).coeff j‖ * (2:ℝ)^((H+1)*(E.order+2)^6)) := by
  sorry

end OMA.S_mo_306489
