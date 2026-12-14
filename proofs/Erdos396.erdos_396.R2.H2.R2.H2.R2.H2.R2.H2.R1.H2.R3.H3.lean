import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R3.H3 := by
  unfold OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R3.H3
  intro n p i hp hi hin hdvd hn1 hn2
  obtain ⟨q, hq⟩ := hdvd
  have hp0 : 0 < p := hp.pos
  have hm : p * q + i = n := by
    rw [← hq]
    exact Nat.sub_add_cancel hin
  rw [hq, Nat.mul_div_cancel_left q hp0, pow_one]
  have hqp : q < p := by
    by_contra h
    push_neg at h
    have h1 := Nat.mul_le_mul_left p h
    nlinarith
  have hq2 : p ≤ 2 * q := by
    by_contra h
    push_neg at h
    have h' : 2 * q + 1 ≤ p := h
    have h1 := Nat.mul_le_mul_left p h'
    nlinarith
  rw [Nat.div_eq_of_lt hqp, mul_zero]
  exact Nat.div_pos hq2 hp0
