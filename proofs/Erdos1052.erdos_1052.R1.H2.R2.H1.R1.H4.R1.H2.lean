import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R1

-- Shorter proof (the first solve keeps its credit, @DPS0340): 2 ^ a + 1 divides n / 2 ^ a, hence n, so its
-- prime factors are prime factors of n; it is odd, so 2 is not one of them; and a >= 1 gives 3 <= 2 ^ a + 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R1.H2 := by
  intro n hn _ h
  have ho : Odd (2 ^ padicValNat 2 n + 1) := (Nat.even_pow.2 ⟨even_two, by omega⟩).add_one
  refine ⟨fun q hq => Finset.mem_erase.2 ⟨?_, Nat.primeFactors_mono
    (h.trans (Nat.div_dvd_of_dvd pow_padicValNat_dvd)) hn.2.ne' hq⟩, ?_⟩
  · rintro rfl
    exact Nat.not_even_iff_odd.2 ho (even_iff_two_dvd.2 (Nat.dvd_of_mem_primeFactors hq))
  · have := Nat.one_lt_two_pow (n := padicValNat 2 n) (by omega)
    omega
