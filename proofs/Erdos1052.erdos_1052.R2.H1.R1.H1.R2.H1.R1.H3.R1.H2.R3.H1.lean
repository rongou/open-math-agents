import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R3
import Mathlib.NumberTheory.Fermat

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R3.H1 := by
  intro s p hp hd
  have hp2 : p ≠ 2 := (Nat.odd_fermatNumber s).ne_two_of_dvd_nat hd
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hp2 hd
  have hp_bound := hp.two_le
  cases k with
  | zero => simp at hk; omega
  | succ k =>
    rw [Nat.succ_mul] at hk
    have := Nat.lt_two_pow_self (n := s + 1)
    omega
