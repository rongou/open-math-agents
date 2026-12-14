import Mathlib

/-!
# A finite formula for logarithmic sine integrals

Azoth asked for a closed form for the integral from zero to infinity of
(log t)^p (sin t)^q / t^r for natural exponents whenever it converges.
https://mathoverflow.net/questions/480018

Write r = m + 1. The convergent range is m < q with m positive or q odd.
The odd case m = 0 includes conditional convergence at infinity. The
conclusion uses limits of ordinary interval integrals and also asserts
integrability at the lower endpoint. The finite formula uses signed Fourier
coefficients and the universal constants Gamma^(n)(1). The recurrence for
gammaCoefficient uses only arithmetic once those constants are supplied.

Carlo Beenakker linked an earlier evaluation in a comment on the question:
https://math.stackexchange.com/q/1909143 . Sidharth Ghoshal suggested
expanding the sine power into exponentials. Formalization by jh005479-sudo
with Codex.
-/

namespace OMA.S_mo_480018

open Complex Finset Filter MeasureTheory
open scoped Topology

noncomputable def gammaCoefficient : ℕ → ℕ → ℂ
  | 0, n => iteratedDeriv n Gamma 1
  | m+1, n => ∑ i ∈ range (n+1), (n.choose i : ℂ) *
      ((-1:ℂ)^i * i.factorial * (-(m+1:ℕ):ℂ)^(-1-(i:ℤ))) * gammaCoefficient m (n-i)

def frequency (q k : ℕ) : ℤ := 2 * (k : ℤ) - q

def coefficient (q k : ℕ) : ℤ := (-1 : ℤ) ^ (q-k) * q.choose k

noncomputable def value (p m q : ℕ) : ℝ :=
  ((∑ j ∈ range (p+2), ((p+1).choose j : ℂ) * gammaCoefficient m j *
    ∑ k ∈ range (q+1), (coefficient q k : ℂ) *
      ((-Complex.log (-(frequency q k : ℂ) * I))^(p+1-j) * (-(frequency q k : ℂ) * I)^m)) /
      (p+1) / (2*I)^q).re

noncomputable def integrand (p q r : ℕ) (t : ℝ) : ℝ :=
  Real.log t ^ p * Real.sin t ^ q / t ^ r

def Converges (p q r : ℕ) : Prop :=
  (∀ b : ℝ, 0 ≤ b → IntervalIntegrable (integrand p q r) volume 0 b) ∧
  ∃ L : ℝ, Tendsto (fun b => ∫ t in 0..b, integrand p q r t) atTop (𝓝 L)

theorem main : ∀ (p q r : ℕ),
    (Converges p q r ↔ 1 ≤ r ∧ r ≤ q ∧ (2 ≤ r ∨ Odd q)) ∧
    (Converges p q r → Tendsto (fun b => ∫ t in 0..b, integrand p q r t) atTop
      (𝓝 (value p (r-1) q))) := by
  sorry

end OMA.S_mo_480018
