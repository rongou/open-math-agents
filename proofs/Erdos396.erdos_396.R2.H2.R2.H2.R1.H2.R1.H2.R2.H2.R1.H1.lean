import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro n p i h
  rcases Nat.eq_zero_or_pos p with hp | hp
  · simp [hp]
  · have := Nat.mod_add_div n p
    rw [show n - i = p * (n / p) by omega]
    simp [hp]
