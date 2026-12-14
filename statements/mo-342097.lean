import Mathlib

/-!
# A non-asymptotic lower bound for the Hermite coefficients of tanh

Source: https://mathoverflow.net/questions/342097

The probabilists' Hermite polynomial of degree (n) has squared norm
(n!) under the standard Gaussian probability measure. The parameter
(a=1/2) gives the standard Gaussian coefficient of tanh, and (a=1)
includes the additional Gaussian factor displayed in the question.

All odd coefficients satisfy a uniform lower bound with exponent
proportional to (sqrt n). At the Boyd scale, the large indices are
exactly the odd integers, so they have natural density one half and
include every nonzero coefficient.
-/

namespace OMA.S_mo_342097

open MeasureTheory

/-- The normalized Hermite integral with Gaussian exponent parameter (a). -/
noncomputable def coefficient (a : ℝ) (n : ℕ) : ℝ :=
  (∫ x : ℝ, Polynomial.aeval x (Polynomial.hermite n) * Real.exp (-a*x^2) * Real.tanh x) /
    (Real.sqrt (n.factorial : ℝ) * Real.sqrt (2*Real.pi))

theorem main :
    ∀ a : ℝ, 1/2 ≤ a →
      ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
        (∀ m : ℕ, coefficient a (2*m) = 0) ∧
        (∀ m : ℕ, c * Real.exp (-d * Real.sqrt ((2*m+1:ℕ):ℝ)) ≤
          |coefficient a (2*m+1)|) ∧
        (∀ (ε : ℝ), 0 ≤ ε → ∀ n : ℕ,
          (c * Real.exp (-d * (n:ℝ) ^ (1/2+ε)) ≤ |coefficient a n|) ↔ Odd n) := by
  sorry

end OMA.S_mo_342097
