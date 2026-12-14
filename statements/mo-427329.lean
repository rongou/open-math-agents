import Mathlib

/-!
# A regularity type question in integral geometry

Source: https://mathoverflow.net/questions/427329
Asked by Ali Taghavi. Credit: @evnsnclr.

If a smooth real-valued function on the plane is integrable on each affine line
and its integrals are jointly real analytic as a function of the line, must the
function itself be real analytic?

The first sentence describes AP¹ as all lines passing through arbitrary points
of the plane. This specifies the standard two-dimensional space of unoriented
affine lines. The same sentence gives its dimension as three, which is a typo
for that space. The graph charts y = m x + b and x = m y + b cover it.
On their overlap the transition is (m, b) ↦ (1/m, -b/m), so the last paragraph's
real analyticity of the line integral is expressed jointly in both charts.

The second sentence asks for a smooth function on ℝ² and integration along each
line. Smooth means C∞, and line integrability is Lebesgue integrability with
respect to Euclidean arclength. Each graph parametrization has constant
positive speed √(1 + m²), so integrability can be tested in the parameter
and the speed factor converts the parameter integral to the arclength integral.

Numerical control. For f(x,y) = exp(-x²-y²), midpoint quadrature on [-10,10]
with 10000 intervals agreed to 14 decimal places with
√π exp(-b²/(1+m²)) for (m,b) = (0,1), (2,1), and (-1/2,2).
The nonzero slopes were also checked in the other chart with the corresponding
reciprocal slope and transformed intercept.
-/

namespace OMA.S_mo_427329

open MeasureTheory

def graphOverX (m b t : ℝ) : ℝ × ℝ := (t, m * t + b)

def graphOverY (m b t : ℝ) : ℝ × ℝ := (m * t + b, t)

noncomputable def integralOverX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (1 + p.1 ^ 2) * (∫ t : ℝ, f (graphOverX p.1 p.2 t))

noncomputable def integralOverY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (1 + p.1 ^ 2) * (∫ t : ℝ, f (graphOverY p.1 p.2 t))

theorem main : ∀ (f : ℝ × ℝ → ℝ),
    ContDiff ℝ ⊤ f →
    (∀ m b, Integrable (fun t => f (graphOverX m b t))) →
    (∀ m b, Integrable (fun t => f (graphOverY m b t))) →
    (∀ p, AnalyticAt ℝ (integralOverX f) p) →
    (∀ p, AnalyticAt ℝ (integralOverY f) p) →
    ∀ p, AnalyticAt ℝ f p := by
  sorry

end OMA.S_mo_427329
