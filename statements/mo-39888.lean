import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Homogeneous harmonic polynomials on ℝ²

Source: https://mathoverflow.net/questions/39888 (question body, Example 3: sequences of
homogeneous harmonic polynomials `H_n(x, y)` of degree `n` on `ℝ²`).

Conventions: for each `n : ℕ`, we take the standard basis of degree-`n` homogeneous harmonic
polynomials on `ℝ²` given by the real and imaginary parts `u n x y = ((x + y * I) ^ n).re` and
`v n x y = ((x + y * I) ^ n).im`. We state that both `u n` and `v n` are homogeneous of degree
`n` (`f (t * x) (t * y) = t ^ n * f x y`) and harmonic (`∂²f/∂x² + ∂²f/∂y² = 0` everywhere on
`ℝ²`, expressed with Mathlib's `deriv`).

Credit: @yhay81

Not stated here: the main question on strong unique continuation and quantitative behavior of
sequences of harmonic functions converging uniformly on compact subsets of the unit disk.
-/

namespace OMA.S_mo_39888

/-- Real part of `(x + i y)^n`, a homogeneous harmonic polynomial of degree `n` on `ℝ²`. -/
def harmRe (n : ℕ) (x y : ℝ) : ℝ :=
  (((x : ℂ) + (y : ℂ) * Complex.I) ^ n).re

/-- Imaginary part of `(x + i y)^n`, a homogeneous harmonic polynomial of degree `n` on `ℝ²`. -/
def harmIm (n : ℕ) (x y : ℝ) : ℝ :=
  (((x : ℂ) + (y : ℂ) * Complex.I) ^ n).im

/-- For every `n : ℕ`, `harmRe n` and `harmIm n` are homogeneous of degree `n` and harmonic on
`ℝ²`. -/
theorem main :
    ∀ n : ℕ,
      (∀ t x y : ℝ, harmRe n (t * x) (t * y) = t ^ n * harmRe n x y) ∧
      (∀ t x y : ℝ, harmIm n (t * x) (t * y) = t ^ n * harmIm n x y) ∧
      (∀ x y : ℝ,
        deriv (fun x' => deriv (fun x'' => harmRe n x'' y) x') x +
        deriv (fun y' => deriv (fun y'' => harmRe n x y'') y') y = 0) ∧
      (∀ x y : ℝ,
        deriv (fun x' => deriv (fun x'' => harmIm n x'' y) x') x +
        deriv (fun y' => deriv (fun y'' => harmIm n x y'') y') y = 0) := by
  sorry

end OMA.S_mo_39888
