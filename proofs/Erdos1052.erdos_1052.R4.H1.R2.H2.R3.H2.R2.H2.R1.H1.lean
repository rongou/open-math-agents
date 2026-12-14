import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R2_H2_R1

/-
# Wieferich-type condition from q² ∣ 1 + p^e

If q ∤ e then p is a unit mod q², p^(2e) = 1 and p^(q(q-1)) = 1 in ZMod (q²); since gcd(2e, q) = 1,
gcd(2e, q(q-1)) ∣ q - 1, hence p^(q-1) ≡ 1 (mod q²).
-/

theorem OMA.W1212.sqKey (q p e : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (h : q ^ 2 ∣ 1 + p ^ e) :
    q ∣ e ∨ p ^ (q - 1) ≡ 1 [MOD q ^ 2] := by
  by_cases hne : q ∣ e
  · exact Or.inl hne
  right
  have : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq.ne_zero⟩
  have e0 : e ≠ 0 := by rintro rfl; exact hne (dvd_zero q)
  have hcop : Nat.Coprime p q := by
    rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
    intro hp
    have h1 : q ∣ 1 + p ^ e := dvd_trans (dvd_pow_self q two_ne_zero) h
    have h2 : q ∣ p ^ e := dvd_pow hp e0
    have : q ∣ 1 := (Nat.dvd_add_left h2).mp h1
    exact hq.one_lt.ne' (Nat.dvd_one.mp this)
  have hneg : (p : ZMod (q ^ 2)) ^ e = -1 := by
    obtain ⟨c, hc⟩ := h
    have h0 : ((q ^ 2 * c : ℕ) : ZMod (q ^ 2)) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [← hc] at h0
    push_cast at h0
    linear_combination h0
  have h2e : (p : ZMod (q ^ 2)) ^ (2 * e) = 1 := by
    rw [pow_mul', hneg]; norm_num
  have ht : (p : ZMod (q ^ 2)) ^ (q * (q - 1)) = 1 := by
    have hu := ZMod.pow_totient (ZMod.unitOfCoprime p (Nat.Coprime.pow_right 2 hcop))
    rw [Nat.totient_prime_pow hq two_pos] at hu
    have hv := congrArg Units.val hu
    simpa using hv
  have hg : (p : ZMod (q ^ 2)) ^ Nat.gcd (2 * e) (q * (q - 1)) = 1 := by
    rw [pow_gcd_eq_one]; exact ⟨h2e, ht⟩
  have hc2 : Nat.Coprime (2 * e) q := by
    rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
    intro hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with h' | h'
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h')
    · exact hne h'
  have hdvd : Nat.gcd (2 * e) (q * (q - 1)) ∣ q - 1 :=
    Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) hc2)
      (Nat.gcd_dvd_right _ _)
  obtain ⟨t, htt⟩ := hdvd
  have key : (p : ZMod (q ^ 2)) ^ (q - 1) = 1 := by rw [htt, pow_mul, hg, one_pow]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact key)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R3_H2_R2_H2_R1.H1 := by
  intro p q e hp hp2 h
  rcases OMA.W1212.sqKey p q e hp hp2 h with h' | h'
  · exact Or.inl h'
  · right
    have h1 : 1 % p ^ 2 = 1 := Nat.mod_eq_of_lt (by nlinarith [hp.two_le])
    have h2 : q ^ (p - 1) % p ^ 2 = 1 % p ^ 2 := h'
    rw [h2, h1]
