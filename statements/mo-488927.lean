import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Tangency and disjointness of disks in a Euclidean circle packing

Source: https://mathoverflow.net/questions/488927 (question body: the definition of a circle
packing in the plane as a collection of disks with disjoint interiors such that adjacent
vertices correspond to touching disks).

Conventions: we work in `EuclideanSpace ℝ (Fin 2)` with open disks `Metric.ball c r` and
closed disks `Metric.closedBall c r` for positive radii `0 < r₁, 0 < r₂`. We state:
1. `Disjoint (Metric.ball c₁ r₁) (Metric.ball c₂ r₂) ↔ r₁ + r₂ ≤ dist c₁ c₂`;
2. `(Metric.closedBall c₁ r₁ ∩ Metric.closedBall c₂ r₂).Nonempty ↔ dist c₁ c₂ ≤ r₁ + r₂`;
3. When the open disks are disjoint, the closed disks touch (intersect) iff `dist c₁ c₂ = r₁ + r₂`.

Credit: @yhay81

Not stated here: Koebe's conformal-mapping proof of the Circle Packing Theorem and the main
question on proving convergence as `ε → 0`.
-/

namespace OMA.S_mo_488927

/-- Disjointness of open disks and tangency of closed disks in `ℝ²` in terms of center distance
and sum of radii. -/
theorem main :
    ∀ (c₁ c₂ : EuclideanSpace ℝ (Fin 2)) (r₁ r₂ : ℝ),
      0 < r₁ → 0 < r₂ →
        (Disjoint (Metric.ball c₁ r₁) (Metric.ball c₂ r₂) ↔ r₁ + r₂ ≤ dist c₁ c₂) ∧
        ((Metric.closedBall c₁ r₁ ∩ Metric.closedBall c₂ r₂).Nonempty ↔
          dist c₁ c₂ ≤ r₁ + r₂) ∧
        (Disjoint (Metric.ball c₁ r₁) (Metric.ball c₂ r₂) →
          ((Metric.closedBall c₁ r₁ ∩ Metric.closedBall c₂ r₂).Nonempty ↔
            dist c₁ c₂ = r₁ + r₂)) := by
  sorry

end OMA.S_mo_488927
