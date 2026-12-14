import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R3

namespace OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R3_H2_R1

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R4 (four_lines_finite)

/-- Choose a witness point for each cell. Its two second-line anchors are
distinct from both cell anchors since the witness lies outside the anchor set.
A random four-coloring therefore keeps a constant expected fraction of the
cells with prescribed colors for all four roles. A dense bipartite graph
contains a fixed-size complete rectangle once the original sides are large. -/
def H1 : Prop :=
  ∀ s : ℕ, ∃ t : ℕ, ∀ V B : Finset ℝ²,
    Disjoint V B →
    ∀ f g : ℝ² → AffineSubspace ℝ ℝ²,
      Disjoint (V.image f) (V.image g) →
      (∀ p ∈ V, p ∈ f p ∧ p ∈ g p) →
      (∀ M ∈ V.image f ∪ V.image g, ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b]) →
      (∃ A ⊆ B, ∃ C ⊆ B, Disjoint A C ∧ t ≤ A.card ∧ t ≤ C.card ∧
        ∀ a ∈ A, ∀ b ∈ C, line[ℝ, a, b] ∈ V.image f) →
      ∃ A ⊆ B, ∃ C ⊆ B, ∃ D ⊆ B \ (A ∪ C), ∃ E ⊆ B \ (A ∪ C),
        Disjoint A C ∧ Disjoint D E ∧ s ≤ A.card ∧ s ≤ C.card ∧
        ∀ a ∈ A, ∀ c ∈ C, ∃ p ∈ V, f p = line[ℝ, a, c] ∧
          ∃ u ∈ D, ∃ v ∈ E, g p = line[ℝ, u, v]

/-- Geometric obstruction for a rectangle with four disjoint anchor classes.
The two endpoints of every second witness line have prescribed classes. -/
def H2 : Prop :=
  ∀ K d : ℕ, ∃ s : ℕ, ∀ V B : Finset ℝ²,
    Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card ^ 2 ≤ K * V.card →
    ∀ f g : ℝ² → AffineSubspace ℝ ℝ²,
      Set.InjOn f V → Set.InjOn g V → Disjoint (V.image f) (V.image g) →
      (∀ p ∈ V, p ∈ f p ∧ p ∈ g p) →
      (∀ M ∈ V.image f ∪ V.image g, ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b]) →
      (∀ p ∈ V, V.card ≤ d * ((four_lines_finite V).toFinset.filter (fun L => p ∈ L)).card) →
      ¬ (∃ A ⊆ B, ∃ C ⊆ B, ∃ D ⊆ B \ (A ∪ C), ∃ E ⊆ B \ (A ∪ C),
        Disjoint A C ∧ Disjoint D E ∧ s ≤ A.card ∧ s ≤ C.card ∧
        ∀ a ∈ A, ∀ c ∈ C, ∃ p ∈ V, f p = line[ℝ, a, c] ∧
          ∃ u ∈ D, ∃ v ∈ E, g p = line[ℝ, u, v])

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R3.H2 := by
  intro extract obstruct K d
  obtain ⟨s, hs⟩ := obstruct K d
  obtain ⟨t, ht⟩ := extract s
  refine ⟨t, ?_⟩
  intro V B hdis hnc hsize f g hf hg hsep hmem hlines hrich hgrid
  exact hs V B hdis hnc hsize f g hf hg hsep hmem hlines hrich
    (ht V B hdis f g hsep hmem hlines hgrid)

end OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1_H2_R3_H2_R1
