import Mathlib

/-!
# Bounded chain components give an asymptotic dimension bound

Christos Kitsios, *Generalised diagonal dimension and applications to large-scale
geometry*, Lemma 3.4 in Section 3.1.
https://arxiv.org/abs/2604.07237

For each scale, the sets obtained by grouping the covering in (3.5) by colour
cover the space. If the chain components in these sets have uniformly bounded
cardinalities at each scale, the asymptotic dimension is at most d.
-/

namespace OMA.S_arxiv_2604_07237

/-- Chains with edge lengths at most r are walks on this graph. -/
def stepGraph {X : Type*} [MetricSpace X] (r : ℝ) (U : Set X) : SimpleGraph U where
  Adj x y := x ≠ y ∧ dist x.val y.val ≤ r
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa only [dist_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The coloured-cover definition of asymptotic dimension at most d. -/
def AsymptoticDimLE (X : Type*) [MetricSpace X] (d : ℕ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ (family : Fin (d + 1) → Set (Set X)) (D : ℝ),
    (∀ x : X, ∃ i S, S ∈ family i ∧ x ∈ S) ∧
    (∀ i S, S ∈ family i → ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) ∧
    (∀ i S T, S ∈ family i → T ∈ family i → S ≠ T →
      ∃ s > r, ∀ x ∈ S, ∀ y ∈ T, s ≤ dist x y)

theorem main : ∀ (X : Type*) [MetricSpace X] (d : ℕ),
    (∀ R : ℝ, 0 < R → ∃ N : ℕ, ∀ x : X, (Metric.closedBall x R).encard ≤ N) →
    (∀ r : ℝ, 0 < r → ∃ (U : Fin (d + 1) → Set X) (N : ℕ),
      (∀ x : X, ∃ i, x ∈ U i) ∧
      (∀ i (C : (stepGraph r (U i)).ConnectedComponent), C.supp.encard ≤ N)) →
    AsymptoticDimLE X d := by
  sorry

end OMA.S_arxiv_2604_07237
