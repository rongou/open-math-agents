import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R3_H2_R3

-- Shorter proof (the first solve keeps its credit): p ^ e = 1 mod 4 (an odd square power, or p = 1 mod 4),
-- so 1 + p ^ e = 2 * odd.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R3_H2_R3.H1 := by
  intro p e hp hp2 h
  have h4 : p ^ e % 4 = 1 := by
    rcases h with ⟨k, rfl⟩ | h
    · obtain ⟨j, rfl⟩ := hp.odd_of_ne_two hp2
      have : (2 * j + 1) ^ 2 % 4 = 1 := by ring_nf; omega
      rw [← two_mul, pow_mul, Nat.pow_mod, this, one_pow]; rfl
    · rw [Nat.pow_mod, h, one_pow]; rfl
  obtain ⟨m, hm⟩ : ∃ m, 1 + p ^ e = 2 * (2 * m + 1) := ⟨p ^ e / 4, by omega⟩
  rw [hm, Nat.factorization_mul two_ne_zero (by omega), Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by omega)]
