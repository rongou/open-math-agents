import OMAReductions.R_Erdos101_erdos_101_R3_H2_R8_H2_R1_H2_R2

namespace OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R1_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical

-- A dense count of ordered rectangles forces any fixed balanced biclique.
def H1 : Prop :=
  ∀ s m : ℕ, 0 < s → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ X Y : Finset ℝ², X.card ≤ n → Y.card ≤ n → ∀ R : ℝ² → ℝ² → Prop,
    n ^ 4 ≤ (2 * s) ^ 4 * ((X ×ˢ X).sum fun xx =>
      (Y.filter (fun y => R xx.1 y ∧ R xx.2 y)).card ^ 2) →
    ∃ A ⊆ X, ∃ D ⊆ Y, A.card = m ∧ D.card = m ∧ ∀ x ∈ A, ∀ y ∈ D, R x y

-- Exclude a fixed complete grid of joins among the first two roles.
def H2 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ m N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ 3 * T.card →
    ∀ W : ℝ² → Fin 4 → ℝ²,
    (∀ p ∈ T \ B, (∀ i, W p i ∈ B) ∧ W p 0 ≠ W p 1 ∧ W p 2 ≠ W p 3 ∧
      line[ℝ, W p 0, W p 1] ≠ line[ℝ, W p 2, W p 3] ∧
      p ∈ line[ℝ, W p 0, W p 1] ∧ p ∈ line[ℝ, W p 2, W p 3]) →
    ∀ c : ℝ² → Fin 16,
    (∀ r : Fin 16, T.card ≤ 48 * s ^ 2 * (B.filter (fun a => c a = r)).card ^ 2) →
    ∀ U : Fin 4 → Finset ℝ²,
      (∀ i, U i ⊆ T \ B) →
      (∀ i, ∀ p ∈ U i, ∀ j : Fin 4, c (W p j) = ⟨4 * i.1 + j.1, by omega⟩) →
      ∀ F : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ a ∈ B, a ∉ L) ∧
          (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q → p ∈ L → q ∈ L →
            ∀ i j k, W p i ≠ W p j → W q k ∉ line[ℝ, W p i, W p j]) ∧
          ∀ i : Fin 4, ∃ p ∈ U i, p ∈ L) →
        (∀ i : Fin 4, ∀ p ∈ U i, T.card ≤ (2 * s) * (F.filter (fun L => p ∈ L)).card) →
        ∀ A ⊆ U 0, ∀ D ⊆ U 1, A.card = m → D.card = m →
          ∃ x ∈ A, ∃ y ∈ D, ∀ L ∈ F, x ∉ L ∨ y ∉ L

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R1_H2_R2.H2 := by
  intro count geom s hs
  obtain ⟨m, M, avoid⟩ := geom s hs
  obtain ⟨N, extract⟩ := count s m hs
  refine ⟨max M N, ?_⟩
  intro T B hn hnc hb hsize W hw c hc U hu hrole F hf hd R hR
  by_contra! dense
  have sub (i : Fin 4) : U i ⊆ T := (hu i).trans Finset.sdiff_subset
  obtain ⟨A, hA, D, hD, ac, dc, complete⟩ :=
    extract T.card ((le_max_right ..).trans hn) (U 0) (U 1)
      (Finset.card_le_card (sub 0)) (Finset.card_le_card (sub 1)) R dense
  obtain ⟨x, hx, y, hy, miss⟩ :=
    avoid T B ((le_max_left ..).trans hn) hnc hb hsize W hw c hc U hu hrole F hf hd
      A hA D hD ac dc
  obtain ⟨L, hL, hxL, hyL⟩ :=
    (hR x (hA hx) y (hD hy)).mp (complete x hx y hy)
  exact (miss L hL).elim (fun h => h hxL) (fun h => h hyL)

end OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R1_H2_R2_H2_R1
