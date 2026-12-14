import OMAReductions.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1

-- Reduction wp-erdos-faber-lovasz-conjecture-on-coloring-unions-of-cliques.R1.H2.R2 of step wp-erdos-faber-lovasz-conjecture-on-coloring-unions-of-cliques.R1.H2
-- Credit: @EN1AK

namespace OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1_H2_R2

/-- Color the vertices shared by several cliques, injectively inside each clique.
 This isolates the genuine coloring core; private vertices are handled separately. -/
def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (k : ℕ) (C : Fin k → Finset V),
    (∀ i, (C i).card = k) →
    (∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) →
    (∀ v : V, ∃ i, v ∈ C i) →
    (∃ i j, i ≠ j ∧ ¬ Disjoint (C i) (C j)) →
    ∃ f : V → Fin k, ∀ i : Fin k, Set.InjOn f
      {v : V | v ∈ C i ∧ ∃ a b : Fin k, a ≠ b ∧ v ∈ C a ∧ v ∈ C b}

/-- Extend a shared-vertex coloring by independently extending the partial coloring in
 each clique.  A private vertex has a unique clique, so these extensions agree globally. -/
def H2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (k : ℕ) (C : Fin k → Finset V) (f : V → Fin k),
    (∀ i, (C i).card = k) →
    (∀ v : V, ∃ i, v ∈ C i) →
    (∀ (v : V) (i j : Fin k),
      (¬ ∃ a b : Fin k, a ≠ b ∧ v ∈ C a ∧ v ∈ C b) →
        v ∈ C i → v ∈ C j → i = j) →
    (∀ i : Fin k, Set.InjOn f
      {v : V | v ∈ C i ∧ ∃ a b : Fin k, a ≠ b ∧ v ∈ C a ∧ v ∈ C b}) →
    (OMA.S_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques.unionGraph C).Colorable k

theorem main : H1 → H2 → OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1.H2 := by
  intro shared extend V _ k C hcard hinter hcov hnondisjoint
  obtain ⟨f, hf⟩ := shared V k C hcard hinter hcov hnondisjoint
  apply extend V k C f hcard hcov
  · intro v i j hv hi hj
    by_contra hij
    exact hv ⟨i, j, hij, hi, hj⟩
  · exact hf

end OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1_H2_R2
