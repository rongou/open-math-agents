import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2.H1 := by
  intro q p a hq hq2 hv
  have hd : q ∣ 1 + p ^ a := by
    by_contra h
    simp [Nat.factorization_eq_zero_of_not_dvd h] at hv
  have hz : 1 + (p : ZMod q) ^ a = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ q).2 hd
  have hm : (p : ZMod q) ^ a = -1 := by linear_combination hz
  dsimp only
  rw [ZMod.natCast_mod]
  constructor
  · apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul, hm]
    norm_num
  · intro h
    have he := orderOf_dvd_iff_pow_eq_one.mp h
    have ht : ((2 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination hz - he
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 q).1 ht)
    have := hq.two_le
    omega
