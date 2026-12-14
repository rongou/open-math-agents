import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R3.H3.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R3.H3.R1
-- Shorter proof (the first solve keeps its credit, @DPS0340).
-- 2 ^ a + 1 divides n / 2 ^ a, hence n, so its prime factors are prime factors of n; it is odd, so 2 is not one of them.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1.H2 := by
  intro n hn _ h
  have ho : Odd (2 ^ n.factorization 2 + 1) := (Nat.even_pow.2 ⟨even_two, by omega⟩).add_one
  refine ⟨fun q hq => Finset.mem_erase.2 ⟨?_, Nat.primeFactors_mono
    (h.trans (Nat.div_dvd_of_dvd (Nat.ordProj_dvd n 2))) hn.2.ne' hq⟩, ho,
    Nat.factorization_def n Nat.prime_two⟩
  rintro rfl
  exact Nat.not_even_iff_odd.2 ho (even_iff_two_dvd.2 (Nat.dvd_of_mem_primeFactors hq))
