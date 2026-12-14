import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H1_R2

/-! Modular non-congruence to `1` for the reduced odd part of `1 + q` modulo a proper divisor candidate `m < q`. -/
-- Credit: @sn31122

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H1_R2.H1 := by
  intro q m t hq hm hmq ht hred
  set v := (1 + q).factorization 2
  have hf : 2 ^ v * ordCompl[2] (1 + q) = 1 + q :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have hv : 2 ^ v = (2 ^ t) ^ (v / t) * 2 ^ (v % t) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have hr : 2 ^ (v % t) * ordCompl[2] (1 + q) ≡ 1 [MOD m] :=
    hred.trans (Nat.mod_eq_of_lt hm).symm
  have hmod : 1 + q ≡ 1 [MOD m] := by
    rw [← hf]
    nth_rw 1 [hv]
    rw [mul_assoc]
    simpa only [one_pow, one_mul] using (ht.pow (v / t)).mul hr
  have hz : q ≡ 0 [MOD m] := Nat.ModEq.add_left_cancel' 1 (by simpa using hmod)
  rcases hq.eq_one_or_self_of_dvd m (Nat.modEq_zero_iff_dvd.mp hz) with h | h <;> omega
