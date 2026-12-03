import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# A convergent finite formula for an expectation of shifted gamma sums

Source: https://mathoverflow.net/questions/381292
Credit: @davidNbreslauer

The coordinates are independent gamma variables with the specified shapes and scales.
The approximants use finitely many elementary evaluations and the coefficients of a
Bernstein polynomial. A computable mesh test bounds the absolute error at any degree.
-/

namespace OMA.S_mo_381292

/-- The integrand after the substitution z = exp(-s), extended at zero by its limit. -/
noncomputable def transformed {m : ℕ} (a b : Fin m → ℝ) (z : ℝ) : ℝ :=
  ∏ j, if z = 0 then 0 else (b j - Real.log z) ^ (-a j)

/-- A polynomial constructed solely from the shifts, exponents and the requested degree. -/
noncomputable def approximationPoly {m : ℕ} (a b : Fin m → ℝ) (N : ℕ) : Polynomial ℝ :=
  ∑ k : Fin (N+1), Polynomial.C (transformed a b ((k : ℝ)/N)) * bernsteinPolynomial ℝ N k

/-- All moments of exp(-S) are products of explicit gamma Laplace transforms. -/
noncomputable def approximation {m n : ℕ} (a b : Fin m → ℝ) (α β : Fin n → ℝ) (N : ℕ) : ℝ :=
  (approximationPoly a b N).sum fun k c => c * ∏ i, (1 + β i * (k : ℝ)) ^ (-α i)

/-- Lower and upper enclosures for a polynomial on a nonnegative interval. -/
noncomputable def polyLo (p : Polynomial ℝ) (u v : ℝ) : ℝ :=
  p.sum fun k c => min (c * u^k) (c * v^k)
noncomputable def polyHi (p : Polynomial ℝ) (u v : ℝ) : ℝ :=
  p.sum fun k c => max (c * u^k) (c * v^k)

/-- A finite error certificate. On each mesh cell compare the polynomial enclosure with the
transformed integrand at its two endpoints. -/
def certified {m : ℕ} (a b : Fin m → ℝ) (N K : ℕ) (e : ℝ) : Prop :=
  0 < K ∧ ∀ j : Fin K,
    let u := (j : ℝ) / K
    let v := ((j : ℝ)+1) / K
    polyHi (approximationPoly a b N) u v - transformed a b u ≤ e ∧
    transformed a b v - polyLo (approximationPoly a b N) u v ≤ e

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

theorem main : ∀ {m n : ℕ} (a b : Fin m → ℝ) (α β : Fin n → ℝ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i),
    let E := ∫ x : Fin n → ℝ, ∏ j, (b j + ∑ i, x i) ^ (-a j)
      ∂Measure.pi (fun i => gammaMeasure (α i) (β i)⁻¹)
    Tendsto (approximation a b α β) atTop (𝓝 E) ∧
      ∀ (N K : ℕ) (e : ℝ), certified a b N K e → |approximation a b α β N - E| ≤ e := by
  sorry

end OMA.S_mo_381292
