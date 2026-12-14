import OMAReductions.R_Erdos101_erdos_101_R5_H2_R4_H2_R2

namespace OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R2_H3_R1

open EuclideanGeometry
open scoped Classical

/-- A dense rectangle family in a four-partite hypergraph contains a
subfamily with large minimum vertex degree. Each first corner accounts for at
most n squared rectangles. Repeatedly deleting low-degree vertices then costs
at most four times n times the degree threshold in edges. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 0 < n →
    ∀ S : Fin 4 → Finset ℝ², (∀ i, (S i).card ≤ n) →
    ∀ E : Finset (Fin 4 → ℝ²), (∀ e ∈ E, ∀ i, e i ∈ S i) →
    ∀ Q : Finset ((Fin 2 → ℝ²) × (Fin 2 → ℝ²)),
    (∀ t ∈ Q, ∀ i j, ∃ e ∈ E, e 0 = t.1 i ∧ e 3 = t.2 j) →
    η * (n : ℝ) ^ 4 ≤ Q.card →
    ∃ G ⊆ E, G.Nonempty ∧ ∀ e ∈ G, ∀ i,
      δ * (n : ℝ) ≤ (G.filter (fun g => g i = e i)).card

/-- In a planar configuration with at most four points on a line, a nonempty
family of strip transversals must have a point of small degree. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ V : Finset ℝ², N ≤ V.card →
    NonCollinearFor 5 (V : Set ℝ²) →
    ∀ S : Fin 4 → Finset ℝ², ∀ f : ℝ² →ₗ[ℝ] ℝ, (∀ i, S i ⊆ V) →
    (∀ i j, i < j → ∀ x ∈ S i, ∀ y ∈ S j, f x < f y) →
    ∀ G : Finset (Fin 4 → ℝ²), G.Nonempty →
    (∀ e ∈ G, (∀ i, e i ∈ S i) ∧ e 1 ∈ line[ℝ, e 0, e 3] ∧ e 2 ∈ line[ℝ, e 0, e 3]) →
    ∃ e ∈ G, ∃ i, ((G.filter (fun g => g i = e i)).card : ℝ) < δ * (V.card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R2.H3 := by
  intro core sparse η hη
  obtain ⟨δ, hδ, prune⟩ := core η hη
  obtain ⟨N, bound⟩ := sparse δ hδ
  refine ⟨max N 1, ?_⟩
  intro V hn hnc S f hSV ho Q hQ
  classical
  let E := (Fintype.piFinset S).filter fun e =>
    e 1 ∈ line[ℝ, e 0, e 3] ∧ e 2 ∈ line[ℝ, e 0, e 3]
  have memE (e) : e ∈ E ↔ (∀ i, e i ∈ S i) ∧
      e 1 ∈ line[ℝ, e 0, e 3] ∧ e 2 ∈ line[ℝ, e 0, e 3] := by
    simp [E]
  by_contra! hbig
  apply False.elim
  obtain ⟨G, hGE, hG, degree⟩ := prune V.card (by omega) S
    (fun i => Finset.card_le_card (hSV i)) E (fun e he => ((memE e).mp he).1) Q (by
      intro t ht i j
      obtain ⟨_, _, hout, b, c, _, _, hbc⟩ := hQ t ht
      obtain ⟨hb, hc, hbl, hcl⟩ := hbc (i,j)
      refine ⟨![t.1 i, b (i,j), c (i,j), t.2 j], (memE _).mpr ⟨?_, hbl, hcl⟩, rfl, rfl⟩
      intro k
      fin_cases k
      · exact (hout i).1
      · exact hb
      · exact hc
      · exact (hout j).2) hbig
  obtain ⟨e, he, i, hlt⟩ := bound V (by omega) hnc S f hSV ho G hG
    (fun e he => (memE e).mp (hGE he))
  exact hlt.not_ge (degree e he i)

end OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R2_H3_R1
