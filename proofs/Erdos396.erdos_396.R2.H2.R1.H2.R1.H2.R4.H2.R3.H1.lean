import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4_H2_R3.H1 := by
  intro p n i j hp hip hin hdvd hj h
  obtain ⟨q, hq⟩ := hdvd
  have hn : n = p * q + i := by omega
  have hdiv : (n - i) / p = q := by rw [hq]; exact Nat.mul_div_cancel_left q hp.pos
  rw [hdiv] at h
  have hpj : 0 < p ^ j := pow_pos hp.pos j
  have hr : q % p ^ j < p ^ j := Nat.mod_lt _ hpj
  have hqd := Nat.div_add_mod q (p ^ j)
  set r := q % p ^ j with hrdef
  set a := q / p ^ j with hadef
  have hlt : p * r + i < p ^ (j + 1) := by
    rw [pow_succ]
    nlinarith
  have hmod : n % p ^ (j + 1) = p * r + i := by
    have : n = (p * r + i) + p ^ (j + 1) * a := by
      rw [pow_succ, hn, ← hqd]; ring
    rw [this, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hlt
  rw [hmod, pow_succ]
  nlinarith
