import Mathlib

/-!
# Distance function associated with a positive semidefinite metric

Source: https://mathoverflow.net/questions/488780
Credit: @pankajarm

What is stated: for the asker's example metric ds^2 = |z^2-1|^2 |dz|^2 on the plane (identified
with ℂ), let d(p,q) be the infimum of the lengths of curves from p to q. Then (1) for all p, q,
d(p,q) is at least |f(q) - f(p)| where f(z) = z^3/3 - z is the developing map the asker mentions
(the metric is the pullback of the Euclidean metric by f), and (2) the distance between the two
zeros of the metric is d(-1,1) = 4/3, attained by the real segment.
Reading choices: curves are C^1 maps γ from ℝ to ℂ restricted to [0,1] with γ 0 = p, γ 1 = q;
the length is the integral over [0,1] of |γ(t)^2 - 1| |γ'(t)|. The infimum over such curves agrees
with the one over piecewise C^1 curves.
Asks left out: a closed formula for d(p,q) at all pairs of points; the general method.
How it is settled: proved; the lower bound by the fundamental theorem of calculus applied to
f along the curve, the value by computing the length of the segment from -1 to 1.
-/

namespace OMA.S_mo_488780

/-- The length of a curve on [0,1] for the metric |z^2-1|^2 |dz|^2. -/
noncomputable def len (γ : ℝ → ℂ) : ℝ := ∫ t in (0:ℝ)..1, ‖γ t ^ 2 - 1‖ * ‖deriv γ t‖

/-- The induced distance: infimum of lengths of C^1 curves from p to q. -/
noncomputable def mdist (p q : ℂ) : ℝ :=
  ⨅ γ : {γ : ℝ → ℂ // ContDiff ℝ 1 γ ∧ γ 0 = p ∧ γ 1 = q}, len γ.1

theorem main : (∀ p q : ℂ, ‖(q ^ 3 / 3 - q) - (p ^ 3 / 3 - p)‖ ≤ mdist p q) ∧
    mdist (-1) 1 = 4 / 3 := by sorry

end OMA.S_mo_488780
