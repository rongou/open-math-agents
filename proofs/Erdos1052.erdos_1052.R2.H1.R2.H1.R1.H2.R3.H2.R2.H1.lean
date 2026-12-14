import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R2

-- Shorter proof (the first solve keeps its credit).
-- p | 1 + q^(2k) makes -1 = (q^k)^2 a square mod p, so p % 4 = 1 for odd p.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R2.H1 := by
  intro p q r hp h2 ⟨k, hk⟩ h
  have := Fact.mk hp
  have := (ZMod.natCast_eq_zero_iff _ p).2 h
  push_cast at this
  have := ZMod.exists_sq_eq_neg_one_iff.1 ⟨(q : ZMod p) ^ k, by rw [← pow_add, ← hk]; linear_combination -this⟩
  have := hp.eq_two_or_odd
  omega
