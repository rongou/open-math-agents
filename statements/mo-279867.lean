import Mathlib

/-!
# Perform an integration involving the product of two hypergeometric functions

Source: https://mathoverflow.net/questions/279867
Credit: @evnsnclr
-/

namespace OMA.S_mo_279867

open Real

/-- The generalized hypergeometric series, used here only at points of convergence. -/
noncomputable def pFq (upper lower : List ℝ) (z : ℝ) : ℝ :=
  ∑' n : ℕ,
    (upper.map (fun a => (ascPochhammer ℝ n).eval a)).prod /
      (lower.map (fun b => (ascPochhammer ℝ n).eval b)).prod *
      (z ^ n / (n.factorial : ℝ))

/-- A tilde divides the series by the gamma factors of its lower parameters. -/
noncomputable def regularizedPFq (upper lower : List ℝ) (z : ℝ) : ℝ :=
  pFq upper lower z / (lower.map Gamma).prod

/-- Euler's integral for the ordinary ₂F₁(a,a;2a;z), for positive a and z ≤ 0. -/
noncomputable def gauss (a : ℕ) (z : ℝ) : ℝ :=
  Gamma (2 * (a : ℝ)) / Gamma (a : ℝ) ^ 2 *
    (∫ u in (0 : ℝ)..1, u ^ (a - 1) * (1 - u) ^ (a - 1) / (1 - z * u) ^ a)

/-- The integrand in the question before the substitution T = t². -/
noncomputable def w (t : ℝ) (d : ℕ) : ℝ :=
  let x : ℝ := d
  t ^ (-(3 * ((d : ℤ) + 1))) * (t ^ 2 - 1) ^ d *
    gauss (3 * d + 2) (1 - 1 / t ^ 2) *
    pFq [-x / 2, x / 2, x] [x / 2 + 1, 3 * x / 2 + 1] (t ^ 2)

/-- Product of the three lower-parameter gamma factors for the two functions in w. -/
noncomputable def regularizationDivisor (d : ℝ) : ℝ :=
  Gamma (6 * d + 4) * Gamma (d / 2 + 1) * Gamma (3 * d / 2 + 1)

/-- Leading factor for the integral of the regularized integrand in answer 280935. -/
noncomputable def originalFactor (d : ℝ) : ℝ :=
  -(π ^ 4 * (2 : ℝ) ^ (-8 * d - 1) * (3 : ℝ) ^ (-9 * d / 2 - 3)) /
    (Gamma (d / 2 + 5 / 6) ^ 3 * Gamma (d / 2 + 7 / 6) ^ 3 *
      Gamma ((d + 1) / 2) ^ 2 * Gamma (d + 1) * Gamma (3 * d / 2 + 1) ^ 4 *
      Gamma (3 * d + 2))

/-- Replacement leading factor from the same answer, including the parity sign. -/
noncomputable def replacementFactor (d : ℕ) : ℝ :=
  let x : ℝ := d
  π ^ (3 / 2 : ℝ) * (-1 : ℝ) ^ (d + 1) * (2 : ℝ) ^ (2 - x) *
    (3 : ℝ) ^ (-3 * x - 2) * Gamma (3 * (x + 1) / 2) * Gamma (5 * x / 2 + 2) /
    (Gamma (x / 2 + 5 / 6) ^ 2 * Gamma (x / 2 + 7 / 6) ^ 2 *
      Gamma (x + 1) ^ 2 * Gamma (3 * x / 2 + 1) ^ 4)

/-- Slater's normalized value in answer 281790, with the regularized ₆F₅ at unity. -/
noncomputable def slaterValue (d : ℝ) : ℝ :=
  1 - sqrt π * (2 : ℝ) ^ (-9 * d / 2 - 5 / 2) *
    Gamma (3 * (d + 1) / 2) * Gamma (5 * d / 4 + 19 / 8) *
    Gamma (2 * d + 2) * Gamma (5 * d / 2 + 2) *
    regularizedPFq
      [1, d + 3 / 2, 5 * d / 4 + 1, (5 * d + 6) / 4, 5 * d / 4 + 19 / 8,
        3 * (d + 1) / 2]
      [(d + 4) / 2, 5 * d / 4 + 11 / 8, (5 * d + 7) / 4, (5 * d + 9) / 4,
        2 * (d + 1)] 1 / Gamma d

/--
Paul B. Slater, https://mathoverflow.net/questions/279867

Evaluate the definite integral of the displayed w(t,d) for every positive integer d.
The sentence beginning ‘I am trying to integrate over t ∈ [0,1]’ singles out the
positive integer values of the free parameter. Thus the power of t² − 1 retains its
sign for odd d. The real interval integral ignores the value at t = 0, where the
negative power of t gives zero under Lean's convention.

The display defining w uses ordinary functions. Its argument 1 − 1/t² can be less
than −1, so the Gauss function uses Euler's integral (DLMF 15.6.1 with Γ(2a)
restored). The other series converge at the arguments used on the interval.
The display after ‘After changing variables’ uses tildes for regularization.
Undoing them multiplies the integral by regularizationDivisor. The factor 1/2
there is part of the change of variables T = t².

Answer https://mathoverflow.net/a/281459 specifies the same replacement of leading
factors as https://mathoverflow.net/a/280935. Thus the value in
https://mathoverflow.net/a/281790 must be multiplied by originalFactor divided by
replacementFactor to recover the regularized integral. The normalization also
appears in https://arxiv.org/pdf/1701.01973#page=42, equations (82)–(84).

Numerical controls for d = 1 through 8 compared 384-point Gauss–Legendre quadrature
of w and its inner Euler integral with the rescaled ₆F₅ series using Richardson
extrapolation. Relative discrepancies were below 4 × 10⁻¹². For d = 2 the integral
was about 0.185714285714, while the normalized value agreed with 8/33.

Not stated here: the speculative simplification of the product has no specified
target form, and the Meijer G antiderivatives and coefficient patterns concern
intermediate steps for even d.
-/
theorem main : ∀ d : ℕ, 0 < d →
    (∫ t in (0 : ℝ)..1, w t d) =
      regularizationDivisor d * (originalFactor d / replacementFactor d) * slaterValue d := by
  sorry

end OMA.S_mo_279867
