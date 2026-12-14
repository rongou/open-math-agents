import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2
import Mathlib

open Finset Nat in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2.H1 := by
  intro p n L hp hn h
  refine (by simp : L = (Icc 1 L).card).trans_le (card_le_card fun j hj => ?_)
  simp only [mem_Icc, mem_filter] at hj ⊢
  have hdvd := (pow_dvd_pow p hj.2).trans h
  have h7 := le_of_dvd (by omega) hdvd
  rw [show n+1 = p^j*(n/p^j)+(n%p^j+1) by rw [← Nat.add_assoc, Nat.div_add_mod]] at hdvd
  have h6 := le_of_dvd (succ_pos _) ((Nat.dvd_add_right (Nat.dvd_mul_right (p^j) (n/p^j))).1 hdvd)
  have hlt := mod_lt n (pow_pos hp.pos j)
  have h1p : 1 < p^j := one_lt_pow (by omega) hp.one_lt
  exact ⟨⟨hj.1, le_log_of_pow_le hp.one_lt (by omega)⟩, by omega⟩
