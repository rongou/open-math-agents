import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H3_R2

/-! A prime factor of the sixth cyclotomic polynomial detects the full three-part. -/

private lemma factor_prime (t : ℕ) (ht : 3 ≤ t) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∣ t * (t - 1) + 1 := by
  let m := t * (t - 1) + 1
  have hl : 3 < m := by
    dsimp [m]
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ t)]
  have h2 : ¬ 2 ∣ m := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    simp only [m, Nat.succ_sub_one]
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.succ_eq_add_one, Nat.add_mod s]
    rcases Nat.mod_two_eq_zero_or_one s with h | h <;> simp [h]
  have h9 : ¬ 9 ∣ m := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    simp only [m, Nat.succ_sub_one, Nat.dvd_iff_mod_eq_zero]
    rw [Nat.add_mod, Nat.mul_mod]
    have hs := Nat.mod_lt s (by decide : 0 < 9)
    rw [Nat.succ_eq_add_one, Nat.add_mod s]
    interval_cases h : s % 9 <;> norm_num
  by_cases h3 : 3 ∣ m
  · obtain ⟨a, ha⟩ := h3
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
    have hd' : q ∣ m := ha ▸ dvd_mul_of_dvd_right hd 3
    refine ⟨q, hq, fun h => h2 (h ▸ hd'), ?_, hd'⟩
    rintro rfl
    exact h9 (ha ▸ Nat.mul_dvd_mul_left 3 hd)
  · obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact ⟨q, hq, fun h => h2 (h ▸ hd), fun h => h3 (h ▸ hd), hd⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H3_R2.H1 := by
  intro p e hp he hk
  obtain ⟨d, hd⟩ : ∃ d, padicValNat 3 e = d + 1 := ⟨_, (Nat.sub_add_cancel (by omega : 1 ≤ padicValNat 3 e)).symm⟩
  let t := p ^ (3 ^ d)
  have hdpos : 1 ≤ d := by omega
  have hpow : 3 ≤ 3 ^ d := by simpa using Nat.pow_le_pow_right (by decide : 0 < 3) hdpos
  have ht : 3 ≤ t := by
    have := Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ 3 ^ d)
    dsimp [t]
    nlinarith [hp.two_le, sq_nonneg (p : ℤ)]
  obtain ⟨q, hq, hq2, hq3, hdiv⟩ := factor_prime t ht
  let : Fact q.Prime := ⟨hq⟩
  have hf := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  push_cast [Nat.cast_sub (by omega : 1 ≤ t)] at hf
  have hthree : (3 : ZMod q) ≠ 0 := by
    change ((3 : ℕ) : ZMod q) ≠ 0
    intro hz
    have h := (ZMod.natCast_eq_zero_iff 3 q).mp hz
    exact hq3 ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h |>.resolve_left hq.ne_one)
  have hc : (t : ZMod q)^3 = -1 := by linear_combination ((t : ZMod q) + 1) * hf
  have oddpow (i : ℕ) : Odd (3 ^ i) := (by decide : Odd 3).pow
  have hsmall : (-(p : ZMod q)) ^ (3 ^ d) = -(t : ZMod q) := by simp [t, (oddpow d).neg_pow]
  have hlarge : (-(p : ZMod q)) ^ (3 ^ (d + 1)) = 1 := by
    rw [pow_succ, pow_mul, hsmall]
    linear_combination -hc
  have ho : orderOf (-(p : ZMod q)) = 3 ^ (d + 1) := by
    apply orderOf_eq_prime_pow _ hlarge
    rw [hsmall]
    intro h
    have h' : (t : ZMod q) = -1 := by linear_combination -h
    rw [h'] at hf
    exact hthree (by linear_combination hf)
  have hminus : orderOf (-1 : ZMod q) = 2 := by simp [orderOf_neg_one, ringChar.eq (ZMod q) q, hq2]
  refine ⟨q, hq, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := (pow_padicValNat_dvd : 3 ^ padicValNat 3 e ∣ e)
    have hneg : (-(p : ZMod q)) ^ e = 1 := by rw [ha, hd, pow_mul, hlarge, one_pow]
    rw [he.neg_pow] at hneg
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -hneg
  · rw [hd]
    calc
      _ = orderOf ((-1 : ZMod q) * -(p : ZMod q)) := by simp
      _ = _ := by
        rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime, hminus, ho]
        simpa [hminus, ho] using (show Nat.Coprime 2 (3 ^ (d + 1)) from (by decide : Nat.Coprime 2 3).pow_right _)
