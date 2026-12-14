import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1.H2 := by
  intro n p hp _
  refine Finset.card_le_card fun j hj => ?_
  obtain ⟨hI, hd⟩ := Finset.mem_filter.mp hj
  have h1 : 1 ≤ j := (Finset.mem_Ico.mp hI).1
  have h2 : p ^ j ≤ 2 * n := by
    calc p ^ j = p * p ^ (j - 1) := by rw [← pow_succ', Nat.sub_add_cancel h1]
      _ ≤ 2 * (n / p ^ (j - 1) % p) * p ^ (j - 1) := Nat.mul_le_mul_right _ hd
      _ = 2 * (n / p ^ (j - 1) % p * p ^ (j - 1)) := mul_assoc _ _ _
      _ ≤ 2 * (n / p ^ (j - 1) * p ^ (j - 1)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.mod_le _ _))
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, Nat.le_log_of_pow_le hp.one_lt h2⟩, hd⟩
