import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1
import Mathlib

/-! Kummer's carry formula for the central binomial coefficient. -/

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R2_H2_R2_H2_R1.H1 := by
  intro p m hp
  have hbound : Nat.log p (m + m) < 2 * m + 1 := by
    simpa [two_mul] using Nat.lt_succ_of_le (Nat.log_le_self p (m + m))
  have hcarry := Nat.factorization_choose' (n := m) (k := m) hp hbound
  simpa only [Nat.centralBinom_eq_two_mul_choose, two_mul] using hcarry.le
