import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R2_H2_R2.H1 := by
  intro m
  apply Finset.card_le_one.mpr
  intro p hp q hq
  obtain ⟨hp, hps⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq, hqs⟩ := Finset.mem_filter.mp hq
  obtain ⟨hpp, hpd, hm⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hqp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  by_contra hne
  have hcop := (Nat.coprime_primes hpp hqp).mpr hne
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (hcop.mul_dvd_of_dvd_of_dvd hpd hqd)
  rcases le_total p q with h | h
  · nlinarith [Nat.mul_le_mul_left p h]
  · nlinarith [Nat.mul_le_mul_right q h]
