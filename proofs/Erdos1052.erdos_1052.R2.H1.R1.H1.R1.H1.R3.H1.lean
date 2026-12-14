import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3

-- Shorter proof (the first solve keeps its credit).
-- 2^a = -1 mod p; with a = 2^v m, y = 2^m has orderOf y = 2^(v+1) dividing p - 1; Fermat reduces a mod p - 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R3.H1 := by
  intro p a hp h2 h
  have := Fact.mk hp
  have : Fact (2 < p) := ⟨hp.two_le.lt_of_ne' h2⟩
  have hq := (ZMod.natCast_eq_zero_iff _ p).2 h
  push_cast at hq
  have hx : (2 : ZMod p) ^ a = -1 := by linear_combination hq
  have hr : a ≠ 0 := by rintro rfl; exact ZMod.neg_one_ne_one (by simpa using hx.symm)
  obtain ⟨m, hm⟩ := pow_padicValNat_dvd (p := 2) (n := a)
  have hy : ((2 : ZMod p) ^ m) ^ 2 ^ padicValNat 2 a = -1 := by rw [← pow_mul, mul_comm, ← hm, hx]
  refine ⟨Nat.pos_of_ne_zero hr, orderOf_eq_prime_pow (by rw [hy]; exact ZMod.neg_one_ne_one) (by rw [pow_succ, pow_mul, hy]; simp) ▸ ZMod.orderOf_dvd_card_sub_one fun h => by simp [h] at hy, (ZMod.natCast_eq_zero_iff _ p).1 ?_⟩
  rw [← Nat.mod_add_div a (p - 1), pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one fun h => by simp [h, hr] at hx] at hq
  push_cast
  linear_combination hq
