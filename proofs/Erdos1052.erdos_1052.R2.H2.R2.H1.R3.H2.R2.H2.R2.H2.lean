import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2_H2_R2

-- Shorter proof: @br4ndyc0ke; first-solve credit is preserved.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R2_H2_R2.H2 := by
  rintro p e - - h ⟨j, rfl⟩
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp
  have hm : p ^ (2*j+1) % 4 = 3 := by
    simp [← two_mul, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h]
  rw [Nat.dvd_iff_mod_eq_zero]
  norm_num
  omega
