import Mathlib

/-!
# Hunting for holomorphic functions part 2: this time with non-local boundary condition

Source: https://mathoverflow.net/questions/299915
Credit: @bufoproover

Fix a real angle h with 0 < h < π/2. Explicitly exhibit a nonconstant
holomorphic function f : Σ → ℂ, where Σ consists of the nonzero complex
numbers z with 0 ≤ arg z ≤ π/2 and arg is the principal argument. Both
rays are included, but the origin is excluded. For every strictly positive
real x, require f(x) to be real and
2 |f(ix)|² = |f(exp(ih) x)|² + 1, where |·| is the complex modulus and
real inputs are embedded in ℂ.

Nonconstancy means that f takes distinct values at two points of Σ.
Holomorphicity on this closed sector is certified by a holomorphic
extension to an open neighborhood of Σ. The extension need only agree
with the exhibited formula on Σ.

The statement tests an explicit witness. Starting with b₀ = 0, iterate
`boundaryStep` and take the pointwise infimum over n = 0, 1, 2, … to
define b. The integrals are with respect to Lebesgue measure on t > 0.
In the formula for f, subtracting b(Im z) inside the integral and adding it
back outside gives a formula usable on the imaginary ray. The value of
the integrand at the single point of vanishing denominator on that ray
is set to zero by total division and does not affect the integral.
-/

namespace OMA.S_mo_299915

open MeasureTheory

def puncturedQuadrant : Set ℂ :=
  {z : ℂ | z ≠ 0 ∧ 0 ≤ Complex.arg z ∧ Complex.arg z ≤ Real.pi / 2}

noncomputable def schwarzIntegral (b : ℝ → ℝ) (z : ℂ) : ℂ :=
  (2 * z / (Real.pi : ℂ)) *
    (∫ t in Set.Ioi (0 : ℝ), (b t : ℂ) / (z ^ 2 + (t : ℂ) ^ 2))

noncomputable def boundaryStep (h : ℝ) (b : ℝ → ℝ) (x : ℝ) : ℝ :=
  let u := -(x * Real.cos h) +
    (schwarzIntegral b (Complex.exp (Complex.I * (h : ℂ)) * (x : ℂ))).re
  Real.log ((1 + Real.exp (2 * u)) / 2) / 2

noncomputable def boundaryData (h x : ℝ) : ℝ :=
  sInf (Set.range (fun n : ℕ =>
    Nat.iterate (boundaryStep h) n (fun _ => 0) x))

noncomputable def exhibitedFunction (h : ℝ) (z : ℂ) : ℂ :=
  let c := boundaryData h z.im
  Complex.exp (-z + (c : ℂ) + schwarzIntegral (fun t => boundaryData h t - c) z)

theorem main :
    ∀ h : ℝ, 0 < h → h < Real.pi / 2 →
      let f := exhibitedFunction h
      (∃ (U : Set ℂ) (g : ℂ → ℂ),
        IsOpen U ∧ puncturedQuadrant ⊆ U ∧ DifferentiableOn ℂ g U ∧
          Set.EqOn g f puncturedQuadrant) ∧
      (∃ z ∈ puncturedQuadrant, ∃ w ∈ puncturedQuadrant, f z ≠ f w) ∧
      (∀ x : ℝ, 0 < x → (f (x : ℂ)).im = 0) ∧
      (∀ x : ℝ, 0 < x →
        2 * ‖f (Complex.I * (x : ℂ))‖ ^ 2 =
          ‖f (Complex.exp (Complex.I * (h : ℂ)) * (x : ℂ))‖ ^ 2 + 1) := by
  sorry

end OMA.S_mo_299915
