import OMAReductions.R_Erdos1052_erdos_1052_R10_H2_R4

-- Step Erdos1052.erdos_1052.R10.H2.R4.H1
-- Each odd prime p with p ^ e % 5 = 4 has 5 dividing 1 + p ^ e, and 2 ^ a % 5 = 4 when a % 4 = 2,
-- so each counted term contributes at least one to the 5-adic balance identity.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R10_H2_R4.H1 := by
  intro n _ h2 h5 hbal
  refine ⟨Nat.Prime.factorization_pos_of_dvd Nat.prime_five (by rintro rfl; simp at h2) h5, ?_⟩
  have f : ∀ m, m % 5 = 4 → 1 ≤ (1 + m).factorization 5 := fun m h =>
    Nat.Prime.factorization_pos_of_dvd Nat.prime_five (by positivity) (by omega)
  rw [hbal]
  refine le_trans (add_comm _ _).le (add_le_add ?_ ?_)
  · split_ifs with h
    · apply f
      rw [← Nat.div_add_mod (padicValNat 2 n) 4, h, pow_add, pow_mul]
      norm_num [Nat.mul_mod, Nat.pow_mod]
    · exact Nat.zero_le _
  · exact (Finset.card_filter _ _).trans_le (Finset.sum_le_sum fun p _ => by
      split_ifs with h
      exacts [f _ h, Nat.zero_le _])
