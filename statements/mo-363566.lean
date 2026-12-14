import Mathlib

/-!
# Conv A = Dual B

Source: https://mathoverflow.net/questions/363566
Credit: @marcusbuffett

For two Euclidean cones, the convex hull of the first equals the dual
of the second exactly when the first hull is closed and the closure
of the second hull equals the dual of the first cone. The arguments
of the two pairings are ordered oppositely.
-/

namespace OMA.S_mo_363566

open scoped RealInnerProductSpace

theorem main : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A B : PointedCone ℝ E),
    (convexHull ℝ (A : Set E) =
      (ProperCone.dual (innerₗ E).flip (B : Set E) : Set E)) ↔
      IsClosed (convexHull ℝ (A : Set E)) ∧
        closure (convexHull ℝ (B : Set E)) =
          (ProperCone.dual (innerₗ E) (A : Set E) : Set E) := by
  sorry

end OMA.S_mo_363566
