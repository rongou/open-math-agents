import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R2.H1
  intro p q e hp _hq he hd
  haveI := Fact.mk hp
  rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
  push_cast at hd ⊢
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow he.ne', add_zero] at hd
    exact one_ne_zero hd
  have key : (q : ZMod p) ^ e = (q : ZMod p) ^ (e % (p - 1)) := by
    conv_lhs => rw [← Nat.div_add_mod e (p - 1)]
    rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hq0, one_pow, one_mul]
  rw [← key]
  exact hd
