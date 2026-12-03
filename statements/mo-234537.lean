import Mathlib
/-! # Every convex sequentially closed set is closed
https://mathoverflow.net/questions/234537
-/
namespace OMA.S_mo_234537
open Filter Topology Set
/-- Points represented by well-founded countably branching limit trees with leaves in `s`. -/
inductive LimitTree {E : Type*} [TopologicalSpace E] (s : Set E) : E → Prop
  | leaf {x} : x ∈ s → LimitTree s x
  | node {u : ℕ → E} {x} : (∀ n, LimitTree s (u n)) → Tendsto u atTop (𝓝 x) → LimitTree s x

theorem main : ∀ (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E],
    (∀ s : Set E, Convex ℝ s → IsSeqClosed s → IsClosed s) ↔
    ∀ s : Set E, ∀ x ∈ closure (convexHull ℝ s), LimitTree (convexHull ℝ s) x := by sorry
end OMA.S_mo_234537
