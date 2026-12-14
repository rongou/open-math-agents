import OMAStatements.S_oeis_a306828

open OMA.S_oeis_a306828 in
theorem OMA.solution : type_of% @OMA.S_oeis_a306828.main := by
  intro lehmer m hm h
  unfold od at h
  have ha := Nat.ordProj_mul_ordCompl_eq_self m.totient 2
  have hb := Nat.ordProj_mul_ordCompl_eq_self (m - 1) 2
  rw [← h] at hb
  have hle : m.totient ≤ m - 1 := by have := Nat.totient_lt m hm.1; omega
  apply lehmer m hm
  rw [← ha, ← hb]
  refine mul_dvd_mul (Nat.pow_dvd_pow 2 ?_) dvd_rfl
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  refine le_of_mul_le_mul_right ?_ (Nat.ordCompl_pos 2
    (Nat.totient_pos.2 (zero_lt_one.trans hm.1)).ne')
  simpa only [ha, hb] using hle
