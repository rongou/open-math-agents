import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6

/-! Fermat reduces the divisibility to the smaller exponent, then LTE adds one factor of q. -/

-- Original proof: @Hankyone; shortened by @P46V using Codex.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R6.H1 := by
  intro a q hq hq2 hqa hqd
  haveI := Fact.mk hq
  obtain ⟨b, rfl⟩ := hqa
  have hodd := hq.odd_of_ne_two hq2
  have hb : q ∣ 2 ^ b + 1 := by
    rw [← ZMod.natCast_eq_zero_iff] at hqd ⊢
    push_cast at hqd ⊢
    rwa [mul_comm q b, pow_mul, ZMod.pow_card] at hqd
  apply (padicValNat_dvd_iff_le (by positivity)).2
  rw [mul_comm q b, pow_mul, ← one_pow q, padicValNat.pow_add_pow hodd hb (by grind [hq.not_dvd_one, Nat.dvd_add_iff_right]) hodd,
    padicValNat_self]
  exact Nat.succ_le_succ (one_le_padicValNat_of_dvd (by positivity) hb)
