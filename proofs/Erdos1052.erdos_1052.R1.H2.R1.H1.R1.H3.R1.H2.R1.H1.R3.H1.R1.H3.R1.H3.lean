import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H3_R1

/-! The odd prime factor bound for unitary perfect numbers. -/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3.H1.R1.H3.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3.H1.R1.H3.R1
-- Credit: @asieke
-- H3 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H3_R1.H3 := by
  intro n hn
  rw [← Finset.filter_ne' n.primeFactors 2]
  exact OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn

