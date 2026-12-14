import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Shifted Gaussian moments via physicists' Hermite polynomials

Source: https://mathoverflow.net/questions/424363 (comment 2 by the question author).
In the discussion of propagating Hermite–Gaussian and flattened beams through paraxial
systems, comment 2 states the 1D shifted Gaussian moment identity
`∫_{-∞}^{∞} x^n exp(-(x - b)^2) dx = (2i)^{-n} √π H_n(ib)`,
where `H_n` is the `n`-th physicists' Hermite polynomial.

Conventions: `physHermite : ℕ → ℂ → ℂ` is defined by the standard three-term recurrence
`H_0(z) = 1`, `H_1(z) = 2z`, `H_{n+2}(z) = 2z H_{n+1}(z) - 2(n + 1) H_n(z)`. The integral
is the Bochner integral over `ℝ` with respect to Lebesgue measure.

Credit: @yhay81

Not stated: the multivariable paraxial beam propagation integrals in the question body.
-/

namespace OMA.S_mo_424363

/-- Physicists' Hermite polynomials `H_n(z)` defined by the three-term recurrence. -/
def physHermite : ℕ → ℂ → ℂ
  | 0, _ => 1
  | 1, z => 2 * z
  | n + 2, z => 2 * z * physHermite (n + 1) z - 2 * ((n + 1 : ℕ) : ℂ) * physHermite n z

theorem main :
    ∀ (n : ℕ) (b : ℝ),
      ∫ x : ℝ, (x : ℂ) ^ n * Complex.exp (-((x - b : ℂ) ^ 2)) =
        (2 * Complex.I) ^ (-(n : ℤ)) * (Real.sqrt Real.pi : ℂ) *
          physHermite n (Complex.I * (b : ℂ)) := by
  sorry

end OMA.S_mo_424363
