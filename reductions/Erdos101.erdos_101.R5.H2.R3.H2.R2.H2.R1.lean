import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3_H2_R2

namespace OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Triangle removal applied to the graph obtained by joining the three
points on each line. Its original triangles are edge-disjoint, so a dense
family forces cubically many additional, noncollinear triangles. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ,
    ∀ (n : ℕ) (B : Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²)),
      M ≤ n → B.card ≤ n →
      (∀ L ∈ G, L ∈ linesWithPointsFor 3 (B : Set ℝ²)) →
      ε * (n : ℝ) ^ 2 ≤ G.card →
      ∃ T : Finset (Fin 3 → ℝ²), δ * (n : ℝ) ^ 3 ≤ T.card ∧
        ∀ t ∈ T, (∀ i, t i ∈ B) ∧ ¬ Collinear ℝ (Set.range t) ∧
          ∀ i j, i ≠ j → line[ℝ, t i, t j] ∈ G

/-- Sparsity of noncollinear triangles whose three extended sides each
contain an external center and a third point of the base set. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ V B P : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      B ⊆ V → P ⊆ V → Disjoint P B →
      ∀ q : Fin 4 → ℝ², (∀ i, q i ∈ V ∧ q i ∉ B ∧ q i ∉ P) →
        (∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
          ¬ Collinear ℝ ({q i, q j, q k} : Set ℝ²)) →
        (∀ i, Set.InjOn (fun p : ℝ² => line[ℝ, q i, p]) (P : Set ℝ²)) →
        (∀ p ∈ P, ∀ i, line[ℝ, q i, p] ∈ linesWithPointsFor 2 (B : Set ℝ²)) →
        ∀ T : Finset (Fin 3 → ℝ²),
          (∀ t ∈ T, (∀ i, t i ∈ B) ∧ ¬ Collinear ℝ (Set.range t) ∧
            ∀ i j, i ≠ j →
              line[ℝ, t i, t j] ∈ linesWithPointsFor 3 (B : Set ℝ²) ∧
              ∃ p ∈ P, p ∈ line[ℝ, t i, t j]) →
          (T.card : ℝ) < ε * (V.card : ℝ) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R2.H2 := by
  intro supersaturation sparse ε hε
  obtain ⟨δ, hδ, M, hM⟩ := supersaturation ε hε
  obtain ⟨N, hN⟩ := sparse δ hδ
  refine ⟨max M N, ?_⟩
  intro V B P hn hnc hBV hPV hd q hq hgen hinj hrays G hG
  by_contra! hlarge
  obtain ⟨T, hcount, hT⟩ := hM V.card B G ((le_max_left _ _).trans hn)
    (Finset.card_le_card hBV) (fun L hL => (hG L hL).1) hlarge
  apply (not_lt_of_ge hcount)
  apply hN V B P ((le_max_right _ _).trans hn) hnc hBV hPV hd q hq hgen hinj hrays T
  intro t ht
  obtain ⟨hb, htri, hsides⟩ := hT t ht
  exact ⟨hb, htri, fun i j hij => hG _ (hsides i j hij)⟩

end OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R2_H2_R1
