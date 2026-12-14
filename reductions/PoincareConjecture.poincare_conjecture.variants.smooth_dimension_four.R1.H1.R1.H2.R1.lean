import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1

/-!
# End Compactness, Simple Connectedness, and Boundary Renormalization for 5D h-Cobordisms

Reduces Freedman's 5D topological h-cobordism theorem
`PoincareConjecture.poincare_conjecture.variants.smooth_dimension_four.R1.H1.R1.H2` by:

* `H1`: proving that closed homotopy-equivalence embeddings `i : A → W` and `j : B → W` into a
  compact Hausdorff simply connected space `W` automatically force `A` and `B` to be compact,
  Hausdorff, and simply connected, and that any un-normalized product homeomorphism
  `Ψ : W ≃ₜ A × I` taking `range i` to `A × {0}` and `range j` to `A × {1}` can be renormalized
  on the `0`-end to satisfy `∀ a, Φ (i a) = (a, 0)` while preserving `Φ '' range j = A × {1}`.
* `H2`: the 5D topological h-cobordism theorem with `T2Space`, `CompactSpace`, and
  `SimplyConnectedSpace` supplied for both boundary components `A` and `B`, requiring only an
  un-normalized product structure sending the two boundary ends to `A × {0}` and `A × {1}`.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R1

open PoincareConjecture Metric Set Topology
open scoped Manifold ContinuousMap unitInterval Topology

/-- Boundary regularity (`T2Space`, `CompactSpace`, `SimplyConnectedSpace`) of the ends of a
compact simply connected h-cobordism, together with boundary reparametrization of any product
structure `W ≃ₜ A × I` to normalize `Φ (i a) = (a, 0)`. -/
def H1 : Prop :=
  ∀ (A B W : Type) [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace W] [T2Space W]
    [CompactSpace W] [SimplyConnectedSpace W]
    (i : A → W) (j : B → W),
    IsClosedEmbedding i → IsClosedEmbedding j →
    (∃ e : A ≃ₕ W, ⇑e.toFun = i) → (∃ e : B ≃ₕ W, ⇑e.toFun = j) →
    T2Space A ∧ CompactSpace A ∧ SimplyConnectedSpace A ∧
    T2Space B ∧ CompactSpace B ∧ SimplyConnectedSpace B ∧
    ∀ Ψ : W ≃ₜ A × I, Ψ '' range i = univ ×ˢ {0} → Ψ '' range j = univ ×ˢ {1} →
      ∃ Φ : W ≃ₜ A × I, (∀ a, Φ (i a) = (a, 0)) ∧ Φ '' range j = univ ×ˢ {1}

/-- Un-normalized 5D topological h-cobordism theorem with compact, Hausdorff, simply connected
boundary components `A` and `B`. -/
def H2 : Prop :=
  ∀ (A B W : Type) [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace W]
    [T2Space A] [CompactSpace A] [SimplyConnectedSpace A]
    [T2Space B] [CompactSpace B] [SimplyConnectedSpace B]
    [T2Space W] [CompactSpace W] [ChartedSpace (EuclideanHalfSpace 5) W] [SimplyConnectedSpace W]
    (i : A → W) (j : B → W),
    IsClosedEmbedding i → IsClosedEmbedding j → Disjoint (range i) (range j) →
    range i ∪ range j = (𝓡∂ 5).boundary W →
    (∃ e : A ≃ₕ W, ⇑e.toFun = i) → (∃ e : B ≃ₕ W, ⇑e.toFun = j) →
    ∃ Ψ : W ≃ₜ A × I, Ψ '' range i = univ ×ˢ {0} ∧ Ψ '' range j = univ ×ˢ {1}

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1.H2 := by
  intro h1 h2 A B W _ _ _ _ _ _ _ i j hi hj hdisj hbd hei hej
  obtain ⟨_, _, _, _, _, _, hnorm⟩ := h1 A B W i j hi hj hei hej
  obtain ⟨Ψ, hΨi, hΨj⟩ := h2 A B W i j hi hj hdisj hbd hei hej
  exact hnorm Ψ hΨi hΨj

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1_H2_R1
