import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H4.R2.H1
/-! n = ordProj[2] n · ordCompl[2] n, and 2 does not divide ordCompl[2] n (Mathlib). -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H4_R2.H1 := by
  intro n hn
  refine ⟨?_, ?_⟩
  · rw [← Nat.factorization_def n Nat.prime_two, Nat.ordProj_mul_ordCompl_eq_self]
  · rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
    exact Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
