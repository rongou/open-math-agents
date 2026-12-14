import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H3_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H2.R2
-- Credit: @ProprietorIvan
-- H1 := ∀ n : ℕ, 0 < n → n = 2 ^ padicValNat 2 n * ordCompl[2] n ∧ Odd (ordCompl[2] n)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H3_R2.H1 := by
  intro n hn
  have hv : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  refine ⟨?_, Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two hn.ne')⟩
  rw [hv]
  exact (Nat.ordProj_mul_ordCompl_eq_self n 2).symm

