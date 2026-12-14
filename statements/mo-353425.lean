import Mathlib

/-!
# $\epsilon$-net under Hausdorff distance

Source: https://mathoverflow.net/questions/353425
Credit: @bry789123-star

The post defines the Hausdorff distance of two linear subspaces `X`, `Y` of `ℝ^n` as the
Hausdorff distance of their unit spheres `{x ∈ X, |x|_2 = 1}` and `{y ∈ Y, |y|_2 = 1}`
(max of the two sup-inf expressions), and observes that if `X` and `Y` have different
dimensions, then this distance is always greater than 1. That observation is stated here.
The distance is taken in `[0, ∞]` (`Metric.hausdorffEDist`, which is literally the max of the
two sup-inf expressions), so an infimum over an empty unit sphere (zero subspace) is `∞`.
The post's actual question, bounds on the size of an `ε`-net of subspaces, is not stated.
-/

namespace OMA.S_mo_353425

theorem main : ∀ (n : ℕ) (X Y : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
    Module.finrank ℝ X ≠ Module.finrank ℝ Y →
    1 < Metric.hausdorffEDist
      ((X : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1)
      ((Y : Set (EuclideanSpace ℝ (Fin n))) ∩ Metric.sphere 0 1) := by
  sorry

end OMA.S_mo_353425
