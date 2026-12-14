import OMAReductions.R_Erdos396_erdos_396_R11_H2_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R11_H2_R2.H2 := by
  intro n p b hp hb
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.centralBinom]
  unfold Nat.centralBinom
  rw [two_mul] at hb ⊢
  have hlog := Nat.log_lt_of_lt_pow (by omega : n + n ≠ 0) hb
  rw [Nat.factorization_choose' hp hlog]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hj, hcarry⟩ := Finset.mem_filter.mp hj
  refine Finset.mem_filter.mpr ⟨hj, n / p ^ j, ?_⟩
  rw [Nat.add_div (pow_pos hp.pos j), if_pos hcarry, two_mul]
