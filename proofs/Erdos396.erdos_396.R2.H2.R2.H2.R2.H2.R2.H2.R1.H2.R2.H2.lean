import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R2.H2 := by
  intro p c r hp h
  have h1 := Nat.mod_pow_succ (b := p) (k := r) (x := c)
  have hpr : 0 < p ^ r := pow_pos hp.pos r
  have h2 : p * p ^ r ≤ 2 * (p ^ r * (c / p ^ r % p)) := by
    calc p * p ^ r = p ^ r * p := by ring
      _ ≤ p ^ r * (2 * (c / p ^ r % p)) := Nat.mul_le_mul_left _ h
      _ = 2 * (p ^ r * (c / p ^ r % p)) := by ring
  rw [h1, pow_succ]
  nlinarith [h2, Nat.zero_le (c % p ^ r)]
