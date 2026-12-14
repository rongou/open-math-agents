import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded

namespace OMA.S_mo_416415

/--
MathOverflow 416415: Geometry and connected sum of aspherical closed manifolds.

A connected sum `M₁ # M₂` of two closed aspherical manifolds (`dim ≥ 3`) never
admits a locally homogeneous Riemannian metric `Γ \ G / K`. This theorem formalizes
both halves of the end-count obstruction:
1. (Homogeneous spaces have at most 2 ends) For any `d : ℕ`, any compact
   path-connected space `F` (modeling `K/H` in `G/H ≅ ℝ^d × (K/H)`), and any
   compact subset `C ⊆ ℝ^d × F`, there exists `R > 0` with `C ⊆ {p | ‖p.1‖ ≤ R}`
   such that the exterior `U_R = {p | R < ‖p.1‖}` is empty if `d = 0`, is the union
   of 2 path-connected subsets if `d = 1`, and is path-connected if `d ≥ 2`.
2. (Free products have infinitely many ends) For any groups `A, B` with `a ∈ A \ {1}`
   and distinct `b₁, b₂ ∈ B \ {1}`, in the Cayley graph of reduced alternating words
   of `A * B`, for every `N : ℕ` there exists a radius `R` and `N` reduced words of
   length `> R + 1` that are pairwise separated by the ball `{w | w.length ≤ R + 1}`
   and each lie in an infinite connected component of its complement.

Credit: @yhay81
-/
theorem main :
    (∀ (d : ℕ) (F : Type*) [TopologicalSpace F] [CompactSpace F]
      (_hF : IsPathConnected (Set.univ : Set F))
      (C : Set (EuclideanSpace ℝ (Fin d) × F)),
      IsCompact C →
      ∃ R : ℝ, 0 < R ∧
        (∀ p ∈ C, ‖p.1‖ ≤ R) ∧
        let U : Set (EuclideanSpace ℝ (Fin d) × F) := {p | R < ‖p.1‖}
        (d = 0 → U = ∅) ∧
        (d = 1 → ∃ U₁ U₂ : Set (EuclideanSpace ℝ (Fin d) × F),
          IsPathConnected U₁ ∧ IsPathConnected U₂ ∧ U = U₁ ∪ U₂) ∧
        (2 ≤ d → IsPathConnected U)) ∧
    (∀ (A B : Type*) [Group A] [Group B]
      (a : A) (_ha : a ≠ 1) (b₁ b₂ : B) (_hb₁ : b₁ ≠ 1) (_hb₂ : b₂ ≠ 1) (_hbne : b₁ ≠ b₂),
      let isReduced : List (A ⊕ B) → Prop := fun w =>
        (∀ x ∈ w, match x with | Sum.inl g => g ≠ 1 | Sum.inr h => h ≠ 1) ∧
        w.IsChain (fun x y => match x, y with
          | Sum.inl _, Sum.inr _ => True
          | Sum.inr _, Sum.inl _ => True
          | _, _ => False)
      let adj : List (A ⊕ B) → List (A ⊕ B) → Prop := fun u v =>
        u.dropLast = v ∨ v.dropLast = u ∨ (u.length = v.length ∧ u.dropLast = v.dropLast)
      ∀ N : ℕ, ∃ R : ℕ, ∃ w : Fin N → List (A ⊕ B),
        (∀ i, isReduced (w i) ∧ R + 1 < (w i).length) ∧
        (∀ i j, i ≠ j →
          ∀ p : List (List (A ⊕ B)),
            p ≠ [] →
            p.head? = some (w i) →
            p.getLast? = some (w j) →
            p.IsChain adj →
            ∃ u ∈ p, u.length ≤ R + 1) ∧
        (∀ i, Set.Infinite {v : List (A ⊕ B) |
          isReduced v ∧
          ∃ p : List (List (A ⊕ B)),
            p.head? = some (w i) ∧
            p.getLast? = some v ∧
            p.IsChain adj ∧
            ∀ u ∈ p, R + 1 < u.length})) := by
  sorry

end OMA.S_mo_416415
