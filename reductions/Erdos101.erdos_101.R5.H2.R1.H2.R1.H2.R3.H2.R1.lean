import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R3

namespace OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R3_H2_R1

open EuclideanGeometry
open scoped Classical

-- Choose a generic linear projection and partition its order into equal-sized blocks.
-- Lines having two points in one block charge an unordered pair in that block.
-- Pigeonholing the remaining lines fixes four distinct blocks in increasing order.
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ U T : Finset ℝ²,
    N ≤ U.card → T ⊆ U → NonCollinearFor 5 (U : Set ℝ²) →
    δ * (U.card : ℝ) ≤ T.card →
    (∀ v ∈ T, ∃ S : Finset (AffineSubspace ℝ ℝ²), δ * (U.card : ℝ) ≤ S.card ∧
      ∀ L ∈ S, v ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
    ∃ (f : ℝ² →ₗ[ℝ] ℝ) (B : Fin 4 → Finset ℝ²) (E : Finset (ℝ² × ℝ²)),
      (∀ i, B i ⊆ U) ∧
      (∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, f x < f y) ∧
      ε * (U.card : ℝ) ^ 2 ≤ E.card ∧
      ∀ e ∈ E, e.1 ∈ B 0 ∧ e.2 ∈ B 3 ∧
        (∃ x ∈ B 1, x ∈ line[ℝ, e.1, e.2]) ∧
        (∃ y ∈ B 2, y ∈ line[ℝ, e.1, e.2])

-- In four ordered strips, bound the endpoint pairs whose segments meet
-- both interior point sets. Only the union of the strips needs general position.
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (n : ℕ) (f : ℝ² →ₗ[ℝ] ℝ)
    (B : Fin 4 → Finset ℝ²) (E : Finset (ℝ² × ℝ²)),
    N ≤ n → (Finset.univ.biUnion B).card ≤ n →
    NonCollinearFor 5 (↑(Finset.univ.biUnion B) : Set ℝ²) →
    (∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, f x < f y) →
    (∀ e ∈ E, e.1 ∈ B 0 ∧ e.2 ∈ B 3 ∧
      (∃ x ∈ B 1, x ∈ line[ℝ, e.1, e.2]) ∧
      (∃ y ∈ B 2, y ∈ line[ℝ, e.1, e.2])) →
    (E.card : ℝ) < ε * (n : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R3.H2 := by
  intro extract bound δ hδ
  obtain ⟨ε, hε, N, pick⟩ := extract δ hδ
  obtain ⟨M, sparse⟩ := bound ε hε
  refine ⟨max N M, ?_⟩
  intro U T hn hTU hnc _ _ _ _ hdeg
  by_contra! hlarge
  obtain ⟨f, B, E, hBU, hord, hmass, hseg⟩ :=
    pick U T ((le_max_left _ _).trans hn) hTU hnc hlarge hdeg
  have hsub : Finset.univ.biUnion B ⊆ U := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact hBU i hi
  have hnc' : NonCollinearFor 5 (↑(Finset.univ.biUnion B) : Set ℝ²) := by
    intro s hs hc
    exact hnc s (hs.trans (by exact_mod_cast hsub)) hc
  exact (not_lt_of_ge hmass) (sparse U.card f B E ((le_max_right _ _).trans hn)
    (Finset.card_le_card hsub) hnc' hord hseg)

end OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R3_H2_R1
