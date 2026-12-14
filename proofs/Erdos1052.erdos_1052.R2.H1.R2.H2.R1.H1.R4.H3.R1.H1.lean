import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H3_R1.H1 := by
  rintro p x e hp hm ⟨k, rfl⟩ hd
  letI : Fact p.Prime := ⟨hp⟩
  let y : ZMod p := (x : ZMod p) ^ k
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hz
  have hy : y ^ 4 = -1 := by
    dsimp [y]
    rw [← pow_mul, Nat.mul_comm]
    linear_combination hz
  have hn : y ≠ 0 := by
    intro h
    simpa [h] using hy
  have hf := ZMod.pow_card_sub_one_eq_one hn
  have he : p - 1 = 4 * (2 * (p / 8) + 1) := by omega
  rw [he, pow_mul, hy, pow_succ, pow_mul] at hf
  norm_num at hf
  have ht : (2 : ZMod p) = 0 := by linear_combination -hf
  have hd2 := (ZMod.natCast_eq_zero_iff 2 p).1 ht
  have := Nat.le_of_dvd (by decide : 0 < 2) hd2
  omega
