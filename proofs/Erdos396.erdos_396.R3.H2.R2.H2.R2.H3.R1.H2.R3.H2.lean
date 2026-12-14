import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3

-- Each power p^j with 1 ≤ j ≤ a divides n + 1, so n leaves remainder p^j - 1.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3.H2 := by
  intro p a n hp hn ha
  have hsub : Finset.Icc 1 a ⊆
      (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    obtain ⟨hj1, hja⟩ := Finset.mem_Icc.mp hj
    have hdvd := (pow_dvd_pow p hja).trans ha
    have hle := Nat.le_of_dvd (Nat.succ_pos n) hdvd
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, Nat.le_log_of_pow_le hp.one_lt (by omega)⟩, ?_⟩
    have hpow : 2 ≤ p ^ j := Nat.le_trans hp.two_le (by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hj1)
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ^ j ≠ 0)
    rw [hd] at hpow hdvd ⊢
    have hrem := Nat.succ_mod_succ_eq_zero_iff.mp (Nat.dvd_iff_mod_eq_zero.mp hdvd)
    rw [hrem]
    omega
  simpa [Nat.card_Icc] using Finset.card_le_card hsub
