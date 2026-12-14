import Mathlib.Analysis.Convex.Function
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Concavity of the distance to the complement of a convex set in a real normed space

Source: https://mathoverflow.net/questions/366521 (question body).

The question asks for a proof that on a finite-dimensional Alexandrov space `X` with nonnegative
curvature, the distance function `x ↦ dist(x, ∂X)` to the boundary is concave along shortest paths.

This formalization states the flat (real normed space / Euclidean) case: for any real normed space
`E` and any convex subset `M ⊆ E` with nonempty complement `Mᶜ`, the distance-to-complement
function `x ↦ Metric.infDist x Mᶜ` is concave on `M` (`ConcaveOn ℝ M`).

Credit: @yhay81

Not stated here: the general case of finite-dimensional nonnegatively curved Alexandrov spaces or
smooth Riemannian manifolds with locally geodesically convex boundary.
-/

namespace OMA.S_mo_366521

/-- For any convex subset `M` with nonempty complement in a real normed space `E`, the distance
to the complement `x ↦ Metric.infDist x Mᶜ` is concave on `M`. -/
theorem main :
    ∀ {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (M : Set E),
      Convex ℝ M → Mᶜ.Nonempty → ConcaveOn ℝ M (fun x => Metric.infDist x Mᶜ) := by
  sorry

end OMA.S_mo_366521
