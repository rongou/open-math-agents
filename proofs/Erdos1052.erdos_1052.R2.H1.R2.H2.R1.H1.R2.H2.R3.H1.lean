import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R3

-- Shorter proof (the first solve keeps its credit).
-- p | 1 + q^r iff x^r = -1 for x = q mod p; in the field ZMod p, y^2 = 1 and y != 1 force y = -1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R3.H1 := by
  intro p q r hp h2
  have := Fact.mk hp
  have : Fact (2 < p) := ⟨hp.two_le.lt_of_ne' h2⟩
  rw [← ZMod.natCast_eq_zero_iff, orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one, pow_mul']
  push_cast
  constructor
  · intro h
    have hx : (q : ZMod p) ^ r = -1 := by linear_combination h
    have hr : r ≠ 0 := by rintro rfl; exact ZMod.neg_one_ne_one (by simpa using hx.symm)
    exact ⟨(orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * r, by omega, by rw [pow_mul', hx]; norm_num⟩)).ne', by rw [hx]; norm_num, by rw [hx]; exact ZMod.neg_one_ne_one⟩
  rintro ⟨-, h, h'⟩
  rcases mul_self_eq_one_iff.1 ((sq _).symm.trans h) with h | h
  · exact absurd h h'
  linear_combination h
