import Mathlib

/-!
# Limit of the weighted squared singular value density

Source: https://mathoverflow.net/questions/451732

The question asks for the limit of `g(x) = x f(x)` when the dimension goes to infinity
first and then the number of Gaussian factors goes to infinity. We use Ipsen's
fixed-factor Fuss–Catalan density, Eq. (3.61) of https://arxiv.org/abs/1510.06128,
as in the question's plot. We use the operator norm convention, so the density's
upper edge is rescaled to 1. The fixed-factor random matrix limit is the input
to this calculation.

For `m ≥ 1` factors, the upper edge before rescaling is
`K_m = (m + 1)^(m + 1) / m^m`. At `0 < θ < π/(m+1)`, the rescaled coordinate is
`sin((m+1)θ)^(m+1) / (K_m * sin θ * sin(mθ)^m)`. We write it with sinc to extend
the coordinate continuously to the two endpoints. Multiplying the density
by its coordinate and changing scale gives
`g(x(θ)) = sin θ * sin((m+1)θ) / (π * sin(mθ))`.

The notebook multiplies the vertical coordinate by `K_m` after computing
`x f(x)` at the original spectral coordinate. We also compute the resulting
nonzero limit curve. At a fixed `t ∈ (0,π)`, set `θ = t/(m+1)`. The two plot
coordinates tend to `sinc(t) * exp(t cos(t) / sin(t) - 1)` and `exp(1)*t/π`.

The claim for `g` itself is that the chart covers every `x ∈ (0,1)`, its weighted density
values lie between 0 and `2/(m+1)`, and the weighted density extended by zero
at and beyond the support endpoints converges uniformly to zero.
The index `n : ℕ` represents `m = n+1` factors.
-/

open Filter Set
open scoped Topology

namespace OMA.S_mo_451732

noncomputable def angleEnd (n : ℕ) : ℝ := Real.pi / ((n : ℝ) + 2)

/-- The spectral coordinate divided by the upper edge. -/
noncomputable def coordinate (n : ℕ) (θ : ℝ) : ℝ :=
  Real.sinc (((n : ℝ) + 2) * θ) ^ (n + 2) /
    (Real.sinc θ * Real.sinc (((n : ℝ) + 1) * θ) ^ (n + 1))

/-- The product of the normalized spectral coordinate and its density. -/
noncomputable def weight (n : ℕ) (θ : ℝ) : ℝ :=
  Real.sin θ * Real.sin (((n : ℝ) + 2) * θ) /
    (Real.pi * Real.sin (((n : ℝ) + 1) * θ))

def IsAngle (n : ℕ) (x θ : ℝ) : Prop :=
  θ ∈ Ioo 0 (angleEnd n) ∧ coordinate n θ = x

/-- The weighted density in the spectral coordinate, with the endpoint values set to zero. -/
noncomputable def weightedDensity (n : ℕ) (x : ℝ) : ℝ := by
  classical
  exact if h : x ∈ Ioo 0 1 ∧ ∃ θ, IsAngle n x θ then weight n (Classical.choose h.2) else 0

/-- The notebook uses a fixed fraction of the allowed angle interval. -/
noncomputable def plotAngle (n : ℕ) (t : ℝ) : ℝ := t / ((n : ℝ) + 2)

/-- The upper edge, also used as the extra vertical scale in the notebook. -/
noncomputable def plotScale (n : ℕ) : ℝ :=
  ((n : ℝ) + 2) * (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1)

theorem main :
    (∀ n : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, ∃ θ, IsAngle n x θ) ∧
    (∀ n : ℕ, ∀ θ ∈ Ioo (0 : ℝ) (angleEnd n),
      0 ≤ weight n θ ∧ weight n θ ≤ 2 / ((n : ℝ) + 2)) ∧
    TendstoUniformly weightedDensity (fun _ => 0) atTop ∧
    (∀ t ∈ Ioo (0 : ℝ) Real.pi,
      Tendsto (fun n : ℕ => (coordinate n (plotAngle n t), plotScale n * weight n (plotAngle n t)))
        atTop (𝓝 (Real.sinc t * Real.exp (t * Real.cos t / Real.sin t - 1),
          Real.exp 1 * t / Real.pi))) := by
  sorry

end OMA.S_mo_451732
