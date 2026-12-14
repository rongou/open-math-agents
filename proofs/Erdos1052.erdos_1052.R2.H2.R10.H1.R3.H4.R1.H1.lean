import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H4_R1

/-! Multiplicative orders of the prime factors left after dividing by 257. -/

private theorem order_shape {a q : ℕ} (ha : a % 16 = 8) (hq : q.Prime)
    (hd : q ∣ 2^a+1) (hne : q ≠ 257) :
    ∃ k, k ∣ a/8 ∧ 1 < k ∧ orderOf (2 : ZMod q) = 16*k ∧ 16*k ∣ q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  have apos : 0 < a := by omega
  have q2 : q ≠ 2 := by
    rintro rfl
    exact absurd ((Nat.dvd_add_right (dvd_pow_self 2 apos.ne')).mp hd) (by decide)
  have hne0 : (2 : ZMod q) ≠ 0 := by
    intro hz
    apply q2
    exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast hz))
  have hneg : (2 : ZMod q)^a = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (2^a+1) q).mpr hd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hm8 : a/8 * 8 = a := by omega
  let u : ZMod q := (2 : ZMod q)^(a/8)
  have hu : u^8 = -1 := by simpa [u, ← pow_mul, hm8] using hneg
  have hnot : u^(2^3) ≠ 1 := by
    change u^8 ≠ 1
    rw [hu]; intro he
    apply hne0
    linear_combination -he
  have hfin : u^(2^(3+1)) = 1 := by
    change u^(8*2) = 1
    rw [pow_mul,hu]; norm_num
  have h16 : orderOf u = 16 := orderOf_eq_prime_pow hnot hfin
  obtain ⟨k,hk⟩ : 16 ∣ orderOf (2 : ZMod q) := h16 ▸ orderOf_pow_dvd (x := (2 : ZMod q)) (a/8)
  have ha2 : (2 : ZMod q)^(16*(a/8)) = 1 := by
    rw [show 16*(a/8) = a*2 by omega,pow_mul,hneg]; norm_num
  have hkd := orderOf_dvd_of_pow_eq_one ha2
  rw [hk] at hkd
  have hkdiv : k ∣ a/8 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 16) hkd
  have hq1 : 16*k ∣ q-1 := hk ▸ ZMod.orderOf_dvd_card_sub_one hne0
  have hk0 : k ≠ 0 := by
    intro hz
    simp [hz] at hq1
    have := hq.two_le
    omega
  have hk1 : k ≠ 1 := by
    intro h1
    have hor : orderOf (2 : ZMod q) = 16 := by simpa [h1] using hk
    have hz := pow_mod_orderOf (2 : ZMod q) a
    rw [hor,ha,hneg] at hz
    apply hne
    apply (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 257)).mp
    apply (ZMod.natCast_eq_zero_iff 257 q).mp
    change (((2^8+1 : ℕ) : ZMod q)) = 0
    push_cast
    linear_combination hz
  exact ⟨k,hkdiv,by omega,hk,hq1⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H4_R1.H1 := by
  intro r F hr hlarge hF p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  have pd := Nat.dvd_of_mem_primeFactors hp
  have odd := hr.odd_of_ne_two (by omega)
  have hd : p ∣ 2^(8*r)+1 := hF ▸ pd.mul_left 257
  have ne : p ≠ 257 := by
    rintro rfl
    have sq : 66049 ∣ 2^(8*r)+1 := hF ▸ Nat.mul_dvd_mul_left 257 pd
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr sq
    push_cast at hz
    rw [pow_mul] at hz
    have pow_one : (-(256 : ZMod 66049))^r = 1 := by
      rw [odd.neg_pow]
      rw [show (2 : ZMod 66049)^8 = 256 by decide] at hz
      linear_combination -hz
    have : Fact (Nat.Prime 257) := ⟨by norm_num⟩
    have ord : orderOf (-(256 : ZMod 66049)) = 257 :=
      orderOf_eq_prime (by decide +kernel) (by decide)
    have d := orderOf_dvd_of_pow_eq_one pow_one
    rw [ord] at d
    have := (hr.eq_one_or_self_of_dvd 257 d)
    omega
  obtain ⟨v,hv⟩ := odd
  obtain ⟨k,hk,hk1,_,hkp⟩ := order_shape (a := 8*r) (by omega) pp hd ne
  rw [Nat.mul_div_cancel_left r (by decide)] at hk
  rwa [(hr.eq_one_or_self_of_dvd k hk).resolve_left (by omega)] at hkp
