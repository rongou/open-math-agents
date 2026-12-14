import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R2_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R2.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R2.H2.R2
-- Credit: @weed1231
-- Kummer (Mathlib: Nat.factorization_choose) with b = 2 m + 1 > log_p (2 m).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R2_H2_R2.H1 := by
  intro p m hp
  have hb : Nat.log p (m + m) < m + m + 1 := by
    have := Nat.log_le_self p (m + m)
    omega
  have hfac : m.centralBinom.factorization p =
      ((Finset.Ico 1 (2 * m + 1)).filter fun i => p ^ i ≤ m % p ^ i + m % p ^ i).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.factorization_choose' hp hb
  rw [hfac]
  simp only [two_mul, le_refl]
