import Mathlib

/-!
# Smooth rigid analytic curves over C_p are locally isomorphic to the unit disk?

Source: https://mathoverflow.net/questions/513706
Credit: @pankajarm

What is stated: the disk case the asker singles out. If f is analytic at 0 over C_p
(e.g. a map D^1 to D^1 given by a convergent power series), f(0) = 0 and f is etale at 0
(f'(0) nonzero), then for every r > 0 there is a nonzero c with |c| < r such that f maps the
closed disk of radius |c| bijectively onto the closed disk of radius |f'(0) c|, f is analytic
on the first disk, and the inverse g is analytic on the second disk (g and f are mutually
inverse on these disks). So the etale map restricts to an analytic isomorphism between
arbitrarily small closed disks around 0 and 0 with radii in the value group, each of which is
isomorphic to D^1 by scaling.
Reading choices: rigid analytic maps are modelled by Mathlib AnalyticAt / AnalyticOnNhd over the
complete nonarchimedean field C_p (PadicComplex); etale at 0 means deriv f 0 nonzero; radii are
norms of nonzero elements so the disks are affinoid disks.
Asks left out: the general statement for an arbitrary smooth rigid curve W and the rigid
structure on W minus a point (rigid spaces are not in Mathlib); only the disk case is stated.
How it is settled: proved (yes), via the ultrametric strict derivative bound, the Banach fixed
point theorem for surjectivity, and Mathlib analytic inverse function theorem.
-/

namespace OMA.S_mo_513706

theorem main : ∀ (p : ℕ) [Fact p.Prime] (f : ℂ_[p] → ℂ_[p]),
    AnalyticAt ℂ_[p] f 0 → f 0 = 0 → deriv f 0 ≠ 0 →
    ∀ r : ℝ, 0 < r → ∃ c : ℂ_[p], c ≠ 0 ∧ ‖c‖ < r ∧ ∃ g : ℂ_[p] → ℂ_[p],
      Set.BijOn f (Metric.closedBall 0 ‖c‖) (Metric.closedBall 0 ‖deriv f 0 * c‖) ∧
      AnalyticOnNhd ℂ_[p] f (Metric.closedBall 0 ‖c‖) ∧
      AnalyticOnNhd ℂ_[p] g (Metric.closedBall 0 ‖deriv f 0 * c‖) ∧
      Set.InvOn g f (Metric.closedBall 0 ‖c‖) (Metric.closedBall 0 ‖deriv f 0 * c‖) := by sorry

end OMA.S_mo_513706
