import Mathlib

/-!
# The Krein-Milman theorem

The question asks what the extreme points of the compact convex space of trace-preserving unital
completely positive maps between `II₁` factors are, noting that by the Krein-Milman theorem the space
is the closed convex hull of its extreme points. Formalized here: the Krein-Milman theorem for a
compact convex subset `K` of a Hausdorff locally convex real topological vector space: `K` is the
closure of the convex hull of its extreme points.

Source: https://mathoverflow.net/questions/446655
-/

namespace OMA.S_mo_446655

theorem main : ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] (K : Set E), IsCompact K → Convex ℝ K →
    closure (convexHull ℝ (K.extremePoints ℝ)) = K := by
  sorry

end OMA.S_mo_446655
