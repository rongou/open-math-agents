import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R3
-- Credit: @weed1231
-- Kummer's theorem (Mathlib: Nat.factorization_choose') with t + t = 2 t and the bound
-- b = log_p (2 t) + 1 gives equality.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H2_R1.H1 := by
  intro p n hp
  simp only [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [Nat.factorization_choose' hp (Nat.lt_succ_self _)]
