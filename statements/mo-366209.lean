import Mathlib

namespace OMA.S_mo_366209

/-- For a compact convex subset `M` of Euclidean space `ℝ^n` with non-empty boundary,
the distance to the boundary `x ↦ dist(x, ∂M)` is concave on `M`. -/
theorem main : ∀ (n : ℕ) (M : Set (EuclideanSpace ℝ (Fin n))),
    Convex ℝ M → IsCompact M → (frontier M).Nonempty →
    ConcaveOn ℝ M (fun x => Metric.infDist x (frontier M)) := by
  sorry

end OMA.S_mo_366209
