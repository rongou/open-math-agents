import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R1_H1_R2.H2 := by
  intro K s e hs
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hpq
    apply Nat.coprime_iff_isRelPrime.mp
    exact Nat.coprime_pow_primes _ _ (hs p hp).1 (hs q hq).1 hpq
  · intro p hp
    exact Nat.dvd_factorial (pow_pos (hs p hp).1.pos _) (hs p hp).2
