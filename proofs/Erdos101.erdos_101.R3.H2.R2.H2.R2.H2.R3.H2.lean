import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R3.H2

Extract an element `p ∈ U = T \ B` to exhibit four pairwise distinct anchors in `B` (`4 ≤ B.card`),
and deduce `1 ≤ (linesWithPointsFor 4 U).ncard` from `3 * T.card ^ 2 ≤ 4 * s * ncard`.

Credit: @DPS0340
-/


open EuclideanGeometry
open scoped Classical
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3.H2 := by
  intro s hs T B hT1
  dsimp only
  intro hUsize hUdense h4dist
  set U := T \ B
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p, hp⟩ := hUne
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, _, _, _⟩ := h4dist p hp
  have hsub : ({a, b, c, d} : Finset ℝ²) ⊆ B := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({a, b, c, d} : Finset ℝ²).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]),
      Finset.card_singleton]
  have hB4 : 4 ≤ B.card := hcard4 ▸ Finset.card_le_card hsub
  have hL1 : 1 ≤ (linesWithPointsFor 4 (U : Set ℝ²)).ncard := by
    by_contra h0
    have hz : (linesWithPointsFor 4 (U : Set ℝ²)).ncard = 0 := by omega
    rw [hz, mul_zero] at hUdense
    nlinarith
  exact ⟨hB4, hL1⟩
