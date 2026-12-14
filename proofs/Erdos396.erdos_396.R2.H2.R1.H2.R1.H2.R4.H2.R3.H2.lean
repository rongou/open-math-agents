import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R3.H2 := by
  intro p q j hp hj h
  have hm : 0 < p ^ j := pow_pos hp.pos j
  by_contra hc
  push Not at hc
  have hq : q = p ^ j * (q / p ^ j) + q % p ^ j := (Nat.div_add_mod q (p ^ j)).symm
  have h2 : 2 * q = p ^ j * (2 * (q / p ^ j)) + 2 * (q % p ^ j) := by
    conv_lhs => rw [hq]
    ring
  have h3 : (2 * q) / p ^ j = 2 * (q / p ^ j) := by
    rw [h2, Nat.mul_add_div hm, Nat.div_eq_of_lt hc, add_zero]
  omega
