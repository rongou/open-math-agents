import Mathlib.Topology.MetricSpace.Basic

/-!
# Metric cross-ratio identities and similarity invariance

Source: https://mathoverflow.net/questions/449424 (question body, item 3).
The question defines the metric cross-ratio on a metric space `(X, d)` as
`B(x, y, x', y') = (d(x, x') d(y, y')) / (d(x, y') d(y, x'))`
and considers the group `Mob(X)` of homeomorphisms preserving `B`.

Conventions: For a `MetricSpace X`, `crossRatio x y x' y'` is defined by the formula above
in `ℝ`. We prove its basic symmetries `B(x, y, x', y') = B(y, x, y', x') = B(x', y', x, y)`,
inversion `B(x, y, y', x') = B(x, y, x', y')⁻¹`, the multiplicative cocycle identity
`B(x, y, x', y') * B(x, y, y', z') = B(x, y, x', z')` (when `x ≠ y'` and `y ≠ y'`), and
invariance under any similarity `f : X → Y` with scale factor `c > 0`.

Credit: @yhay81

Not stated: local compactness of `Mob(X)` and the question's main query on whether the
fundamental group of a finite-volume pinched negatively curved cusped manifold is a
non-uniform lattice in `Mob(X)`.
-/

namespace OMA.S_mo_449424

/-- The metric cross-ratio `(d(x, x') * d(y, y')) / (d(x, y') * d(y, x'))`. -/
noncomputable def crossRatio {X : Type} [MetricSpace X] (x y x' y' : X) : ℝ :=
  (dist x x' * dist y y') / (dist x y' * dist y x')

theorem main :
    ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y],
      (∀ x y x' y' : X,
        crossRatio x y x' y' = crossRatio y x y' x' ∧
        crossRatio x y x' y' = crossRatio x' y' x y ∧
        crossRatio x y y' x' = (crossRatio x y x' y')⁻¹) ∧
      (∀ x y x' y' z' : X, x ≠ y' → y ≠ y' →
        crossRatio x y x' y' * crossRatio x y y' z' = crossRatio x y x' z') ∧
      (∀ (f : X → Y) (c : ℝ), 0 < c → (∀ a b : X, dist (f a) (f b) = c * dist a b) →
        ∀ x y x' y' : X, crossRatio (f x) (f y) (f x') (f y') = crossRatio x y x' y') := by
  sorry

end OMA.S_mo_449424
