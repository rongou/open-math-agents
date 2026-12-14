import Mathlib

/-!
# Pointwise inverse Mellin transform of ζ(s−1)/s

Ofir Gorodetsky asks for the inverse Mellin transform on the vertical line
with real part between 1/2 and 3/2. With y = 1/x the value is the sum
of positive integers up to y, counting the endpoint with half weight,
minus y²/2. The symmetric integral converges at every positive x.
The formula gives zero at reciprocal integers, both signs between them,
the exact tail for x > 1, and an oscillatory leading term with absolute
error at most 1/8 away from the jumps as x tends to zero.

In the original discussion reuns suggested the distributional formula
by shifting a smoothed Perron integral. Here the integral is unsmoothed.

https://mathoverflow.net/questions/392240
-/
open Real Filter Complex MeasureTheory
open scoped Topology
noncomputable section
namespace OMA.S_mo_392240

/-- Sum of the positive integers up to y with half weight at equality. -/
def counted (y : ℝ) : ℝ :=
  let m : ℝ := ⌊y⌋₊
  (m*(m+1) - (if m=y then m else 0))/2
/-- The weighted sum after subtraction of the residue at two. -/
def remainder (y : ℝ) : ℝ := counted y - y^2/2

/-- Symmetrically truncated inverse Mellin integral in its height parameter. -/
def inverseMellin (c x T : ℝ) : ℂ :=
  (2*(Real.pi:ℂ))⁻¹ * ∫ t in -T..T,
    let z : ℂ := (c:ℂ) + t*I
    riemannZeta (z-1) * (x:ℂ)^(-z) / z

theorem main :
    (∀ (c x : ℝ), 1/2 < c → c < 3/2 → 0 < x →
      Tendsto (inverseMellin c x) atTop (𝓝 (remainder x⁻¹:ℂ))) ∧
    (∀ n : ℕ, remainder n = 0) ∧
    (∀ x : ℝ, 1 < x → remainder x⁻¹ = -1/(2*x^2)) ∧
    (∀ (m : ℕ) (u : ℝ), 0 < u → u < 1 →
      remainder (m+u) = (m:ℝ)*(1/2-u)-u^2/2 ∧
      |remainder (m+u) - (m+u)*(1/2-u)| ≤ 1/8) ∧
    (∀ m : ℕ, 0 < m → 0  <  remainder (m+1/4) ∧ remainder (m+3/4) < 0) := by
  sorry

end OMA.S_mo_392240
