import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R2.H1

Use `(T \ B).card + B.card = T.card` (`B ⊆ T`) and monotonicity `U.card ≤ T.card ≤ 2 * U.card`.

Credit: @DPS0340
-/

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2.H1 :=
by
  intro s C T B hBT hBcard
  dsimp only
  intro hUsize hUdense
  have hsum : (T \ B).card + B.card = T.card := Finset.card_sdiff_add_card_eq_card hBT
  have hBU : B.card ≤ (T \ B).card := by omega
  have hB2U : B.card ^ 2 ≤ 2 * C * (T \ B).card := by nlinarith
  have hUT : (T \ B).card ≤ T.card := by omega
  have hU3 : 3 * (T \ B).card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard := by
    nlinarith
  exact ⟨hBU, hB2U, hU3⟩
