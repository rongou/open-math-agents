import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R2_H2_R1

-- Shorter proof: ported from the twin step Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R1.H2.R2.H2.R2.H1 (identical hypothesis statement).
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R1.H2.R2.H2.R2
-- Kummer (Mathlib: Nat.factorization_choose') with the bound 2 X + 1 > log_p (2 X).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro p X hp
  have hb : Nat.log p (X + X) < X + X + 1 := by
    have := Nat.log_le_self p (X + X)
    omega
  have hfac : X.centralBinom.factorization p =
      ((Finset.Ico 1 (2 * X + 1)).filter fun i => p ^ i ≤ X % p ^ i + X % p ^ i).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.factorization_choose' hp hb
  rw [hfac]
  simp only [two_mul, le_refl]
