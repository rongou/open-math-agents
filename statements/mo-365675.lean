import Mathlib

namespace OMA.S_mo_365675

/-- Refutation of the claim in MathOverflow 365675 that only rectangles admit
perfectly uniform flat foldings: there exists a convex, non-centrally-symmetric
(hence non-rectangular) planar polygon `P` admitting a continuous, non-stretching,
piecewise-isometric 2-layer uniform flat folding onto a region `Q`. -/
theorem main :
    ∃ (P Q P₁ P₂ : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ × ℝ),
      Convex ℝ P ∧
      ¬ (∃ c : ℝ × ℝ, ∀ x : ℝ × ℝ, x ∈ P ↔ (2 • c - x) ∈ P) ∧
      Continuous f ∧
      (∀ x y : ℝ × ℝ, dist (f x) (f y) ≤ dist x y) ∧
      f '' P = Q ∧
      P = P₁ ∪ P₂ ∧
      (∀ x ∈ P₁, ∀ y ∈ P₁, dist (f x) (f y) = dist x y) ∧
      (∀ x ∈ P₂, ∀ y ∈ P₂, dist (f x) (f y) = dist x y) ∧
      (∀ q ∈ interior Q, Set.ncard {p ∈ P | f p = q} = 2) := by
  sorry

end OMA.S_mo_365675
