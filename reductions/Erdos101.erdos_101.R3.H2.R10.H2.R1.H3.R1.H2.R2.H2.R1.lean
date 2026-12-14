import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1_H2_R2

namespace OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical Finset

/-- A high minimum line degree forces many ordered bipartite rectangles
by two applications of the common-neighbor count. -/
def H1 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ k : ℕ, ∀ T V : Finset ℝ², V ⊆ T →
    ∀ F : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (V.filter (fun p => p ∈ L)).card = 4) →
      ∀ color : ℝ² → Fin 4,
      (∀ L ∈ F, ∀ i : Fin 4, (V.filter (fun p => p ∈ L ∧ color p = i)).card = 1) →
      V.Nonempty → (∀ p ∈ V, T.card < 8 * s * (F.filter (fun L => p ∈ L)).card) →
    let A := V.filter (fun p => color p = 0)
    let D := V.filter (fun p => color p = 1)
    let adj := fun p q : ℝ² => ∃ L ∈ F, p ∈ L ∧ q ∈ L
    let rectangles := ((A ×ˢ A) ×ˢ (D ×ˢ D)).filter (fun z =>
      adj z.1.1 z.2.1 ∧ adj z.1.1 z.2.2 ∧ adj z.1.2 z.2.1 ∧ adj z.1.2 z.2.2)
    T.card ^ 4 < k * rectangles.card

/-- The two-color incidence graph supported by the witnessed system has
asymptotically vanishing ordered rectangle density. -/
def H2 : Prop :=
  ∀ k C : ℕ, ∃ N : ℕ,
    ∀ T B V : Finset ℝ², N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
      B ⊆ T → V ⊆ T \ B → 2 * (T \ B).card ≤ B.card ^ 2 → B.card ^ 2 ≤ C * T.card →
      ∀ W : ℝ² → Finset (AffineSubspace ℝ ℝ²),
        (∀ p ∈ V, (W p).card = 2 ∧ ∀ K ∈ W p, p ∈ K ∧
          ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ K = line[ℝ, a, b]) →
        (∀ p ∈ V, ∀ q ∈ V, p ≠ q → Disjoint (W p) (W q)) →
        ∀ F : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (V.filter (fun p => p ∈ L)).card = 4) →
          ∀ color : ℝ² → Fin 4,
          (∀ L ∈ F, ∀ i : Fin 4,
            (V.filter (fun p => p ∈ L ∧ color p = i)).card = 1) →
    let A := V.filter (fun p => color p = 0)
    let D := V.filter (fun p => color p = 1)
    let adj := fun p q : ℝ² => ∃ L ∈ F, p ∈ L ∧ q ∈ L
    let rectangles := ((A ×ˢ A) ×ˢ (D ×ˢ D)).filter (fun z =>
      adj z.1.1 z.2.1 ∧ adj z.1.1 z.2.2 ∧ adj z.1.2 z.2.1 ∧ adj z.1.2 z.2.2)
    k * rectangles.card ≤ T.card ^ 4

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1_H2_R2.H2 := by
  classical
  intro many few s C hs
  obtain ⟨k, lower⟩ := many s hs
  obtain ⟨N, upper⟩ := few k C
  refine ⟨N, ?_⟩
  intro T B V hN hnc hB hV hlo hhi W hw hd F hf color hc hne
  by_contra! h
  have hVT : V ⊆ T := fun p hp => (Finset.mem_sdiff.mp (hV hp)).1
  exact (Nat.not_lt_of_ge (upper T B V hN hnc hB hV hlo hhi W hw hd F hf color hc))
    (lower T V hVT F hf color hc hne h)

end OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1_H2_R2_H2_R1
