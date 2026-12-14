import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R3.H1

Credit: @DPS0340
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R1_H2_R2_H3_R3.H1 := by
  intro I f M hM
  calc ∑ i ∈ I, f i ≤ ∑ _i ∈ I, M := Finset.sum_le_sum hM
    _ = M * I.card := by simp [mul_comm]
