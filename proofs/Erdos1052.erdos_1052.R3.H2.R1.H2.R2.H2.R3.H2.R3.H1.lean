import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R3

-- Shorter proof: @br4ndyc0ke; first-solve credit is preserved.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R2_H2_R3_H2_R3.H1 := by
  intro n B hn h
  simpa only [Finset.prod_const, ← Nat.prod_primeFactors_pow_factorization hn.ne'] using
    (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) h)
