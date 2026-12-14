import Mathlib

/-!
# Zeta zero ordinates relative to the midpoints of their assigned Gram intervals

Source: Agno, https://mathoverflow.net/questions/366237
Credit: @Eloitor

The body asks about the Gaussian shape of the histograms. We state the limiting
law for the first N terms of each of the three statistics in the post. In
particular, the scale of the raw displacements tends to zero, so their unscaled
empirical laws concentrate at zero and cannot be uniform on a nondegenerate
interval. The standard deviations quoted for the transformed data are finite
sample fits.

For the scale see M. A. Korolev, https://arxiv.org/abs/1011.3997, §3, Theorem 10.
His comparison point tₙ is the right endpoint gₙ₋₁. The spacing is asymptotic
to 2π / log n, negligible on the scale √(2 log log n) / log n. The derivative
of t ↦ t log t at the midpoint is asymptotic to log n.
-/

namespace OMA.S_mo_366237

open Filter ProbabilityTheory
open scoped Topology

/-- Count all nontrivial zeros with ordinates in (0,T], including multiplicities. -/
noncomputable def zeroCount (T : ℝ) : ℕ :=
  ∑ᶠ ρ ∈ {s ∈ riemannZetaZeros | 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T},
    analyticOrderNatAt riemannZeta ρ

/-- The n-th positive ordinate, starting at n = 1. Ties give repeated ordinates. -/
noncomputable def ordinate (n : ℕ) : ℝ :=
  sInf {T : ℝ | 0 ≤ T ∧ n ≤ zeroCount T}

/-- Riemann–Siegel theta, integrating its derivative to take the continuous
argument with value zero at the origin. -/
noncomputable def theta (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t,
    ((Complex.digamma (1 / 4 + Complex.I * (u : ℂ) / 2)).re - Real.log Real.pi) / 2

/-- The largest nonnegative solution of θ(t) = πr selects the increasing branch.
Integer levels starting at -1 give the Gram points, half-integers the phase midpoints. -/
noncomputable def phasePoint (r : ℝ) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ theta t = Real.pi * r}

/-- The interval is assigned by index, even when it does not contain the zero. -/
noncomputable def midpoint (n : ℕ) : ℝ :=
  (phasePoint ((n : ℝ) - 2) + phasePoint ((n : ℝ) - 1)) / 2

/-- The empirical CDF of the first N values divided by scale N tends to Φ. -/
def asymptoticallyNormal (d scale : ℕ → ℝ) : Prop :=
  ∀ x : ℝ, Tendsto (fun N : ℕ =>
    (((Finset.Icc 1 N).filter fun n => d n ≤ x * scale N).card : ℝ) / N)
    atTop (𝓝 (cdf (gaussianReal 0 1) x))

/-- The three displacements dₙ, dₙ* and d̂ₙ from the question. -/
theorem main :
    let width := fun N : ℕ => Real.sqrt (2 * Real.log (Real.log N))
    let rawWidth := fun N : ℕ => width N / Real.log N
    asymptoticallyNormal (fun n => ordinate n - midpoint n) rawWidth ∧
    asymptoticallyNormal (fun n =>
      ordinate n * Real.log (ordinate n) - midpoint n * Real.log (midpoint n)) width ∧
    asymptoticallyNormal (fun n => ordinate n - phasePoint ((n : ℝ) - 3 / 2)) rawWidth := by
  sorry

end OMA.S_mo_366237
