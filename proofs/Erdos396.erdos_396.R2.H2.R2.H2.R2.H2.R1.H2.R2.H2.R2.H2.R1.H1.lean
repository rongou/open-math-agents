import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R2_H2_R2_H2_R1.H1 := by
  intro p m r h
  rw [Nat.mod_pow_succ, Nat.pow_succ]
  calc p ^ r * p ≤ p ^ r * (2 * (m / p ^ r % p)) := Nat.mul_le_mul_left (p ^ r) h
    _ = 2 * (p ^ r * (m / p ^ r % p)) := by ring
    _ ≤ 2 * (m % p ^ r + p ^ r * (m / p ^ r % p)) :=
        Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
