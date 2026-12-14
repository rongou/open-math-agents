import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H4.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R3.H3.R1.H4.R1
-- Credit: @ProprietorIvan
-- H1 := ∀ n : ℕ, 0 < n → 2 ^ padicValNat 2 n ∣ n ∧ padicValNat 2 n = n.factorization 2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R3_H3_R1_H1_R1.H1 := by
  intro n _
  exact ⟨pow_padicValNat_dvd, (Nat.factorization_def n Nat.prime_two).symm⟩

