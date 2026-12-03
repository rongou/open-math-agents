import Mathlib

/-! # Grassmannian of oriented real k-planes
https://mathoverflow.net/questions/117288 -/
namespace OMA.S_mo_117288
open Set Filter Topology
abbrev Plane (k n : ℕ) := {P : Submodule ℝ (Fin n → ℝ) // Module.finrank ℝ P = k}
abbrev OrPlane (k n : ℕ) := (P : Plane k n) × Orientation ℝ P.val (Fin k)

/-- Affinely parametrized geodesic of speed c: locally distance minimizing at that speed. -/
def Geod {X : Type*} [MetricSpace X] (c : ℝ) (g : ℝ → X) : Prop :=
  ∀ t, ∃ u ∈ 𝓝 t, ∀ a ∈ u, ∀ b ∈ u, dist (g a) (g b) = c * dist a b

theorem main : ∀ (k n : ℕ), 0 < k → k < n →
  ∀ [MetricSpace (Plane k n)] [MetricSpace (OrPlane k n)],
  (∀ x : OrPlane k n, ∃ u ∈ 𝓝 x, ∀ a ∈ u, ∀ b ∈ u, dist a.1 b.1 = dist a b) →
  ∀ (g : ℝ → OrPlane k n), Continuous g → ∀ c : ℝ, 0 ≤ c →
  (Geod c g ↔ Geod c (fun t => (g t).1)) := by sorry
end OMA.S_mo_117288
