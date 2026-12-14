import Mathlib

/-!
# An interesting sequence of numbers arising from the Riemann hypothesis

Source: https://mathoverflow.net/questions/375002
Asker: user167505
Credit: @evnsnclr

The threshold sequence converges to the base of the natural logarithm. The
question about its limit presupposes that the sequence exists. The update
credits Emil Jeřábek with identifying the limit as e.
https://mathoverflow.net/questions/375002#comment950715_375002

The terms are indexed by positive natural exponents, starting with the
displayed power one and then the powers two, three, and so on. The plots
start at 1, where the logarithmic integral is singular, and the asker
reports noninteger thresholds, so the cutoffs and inputs are real and
greater than 1. The question requires strict positivity for every x at
or above the cutoff. A term is the infimum of those cutoffs. This covers
both prime jumps and the zero crossings described in Jeřábek’s comment,
where strict positivity can leave the infimum unattained.
https://mathoverflow.net/questions/375002#comment950783_375002

The original Mathematica plot uses PrimePi and LogIntegral. PrimePi
counts primes at or below x, so it is applied to the natural floor of x.
LogIntegral is the unshifted principal-value logarithmic integral.
For x > 1 the definition uses the convergent series for Ei(log x).
https://dlmf.nist.gov/6.2.E8
https://dlmf.nist.gov/6.6.E1

Numerical controls at 45-digit working precision used trial division and
compared the series with mpmath li at e. Both gave approximately 1.8951178164,
with the plotted margin approximately -0.8295172814. Evaluating the margins
at and one millionth below the reported prime cutoffs showed sign changes
for exponents 1, 2, 4, 5, and 6. Both samples for exponent 3 were positive.
Local zero crossings for exponents 7, 8, and 9 were approximately
4.3256386742, 3.8591969169, and 3.5462769119, close to the reported values.

Not stated here: general information about the sequence and further terms
are open-ended requests. The RH implication for positivity and the
continuous asymptotic equivalents are separate questions. The exact
seventh term is a separate request with no proposed exact form.
-/

namespace OMA.S_mo_375002

open scoped Topology

noncomputable def logIntegral (x : ℝ) : ℝ :=
  Real.eulerMascheroniConstant + Real.log (Real.log x) +
    ∑' k : ℕ, (Real.log x) ^ (k + 1) / ((k + 1 : ℕ) * (k + 1).factorial : ℝ)

noncomputable def margin (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt x * (Real.log x) ^ n / (8 * Real.pi) -
    |(Nat.primeCounting ⌊x⌋₊ : ℝ) - logIntegral x|

def cutoffs (n : ℕ) : Set ℝ :=
  {a | 1 < a ∧ ∀ x : ℝ, a ≤ x → 0 < margin n x}

theorem main : ∀ a : ℕ → ℝ,
    (∀ n : ℕ, 0 < n → IsGLB (cutoffs n) (a n)) →
    Filter.Tendsto a Filter.atTop (𝓝 (Real.exp 1)) := by
  sorry

end OMA.S_mo_375002
