import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Existence and non-uniqueness of foot points to a compact subset in a metric space

Source: https://mathoverflow.net/questions/245458 (question body).
Credit: @yhay81

The question states as a preliminary fact that for a compact subset `K` of a metric space
`(M, d)` and any point `x ∈ M \ K`, there exists a foot point `z_x ∈ K` (not necessarily
unique) such that `d(x, K) = d(x, z_x)`. Here we formalize both halves of this claim:
1. For any metric space `M`, any nonempty compact subset `K ⊆ M`, and any `x ∈ M \ K`,
   there exists `z ∈ K` with `Metric.infDist x K = dist x z`.
2. Such a foot point is not unique in general: in `ℝ`, there exist a nonempty compact set
   `K ⊆ ℝ`, a point `x ∉ K`, and distinct `z₁, z₂ ∈ K` both achieving `Metric.infDist x K`.

Not stated here: the main question's inquiry about whether, in a compact `n`-dimensional
Alexandrov space without boundary, the geodesic from `z_x` to `x` is extendable for
`ℋ^n`-almost every `x ∈ M \ K`.
-/

namespace OMA.S_mo_245458

theorem main :
    (∀ (M : Type) [MetricSpace M] (K : Set M),
      IsCompact K → K.Nonempty → ∀ x : M, x ∉ K →
        ∃ z ∈ K, Metric.infDist x K = dist x z) ∧
    (∃ (K : Set ℝ) (x : ℝ),
      IsCompact K ∧ K.Nonempty ∧ x ∉ K ∧
        ∃ z₁ ∈ K, ∃ z₂ ∈ K, z₁ ≠ z₂ ∧
          Metric.infDist x K = dist x z₁ ∧ Metric.infDist x K = dist x z₂) := by
  sorry

end OMA.S_mo_245458
