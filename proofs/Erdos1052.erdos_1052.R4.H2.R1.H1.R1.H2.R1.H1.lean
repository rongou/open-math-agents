import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1.H1 := by
  rintro q e hq hq3 he ⟨k, rfl⟩
  rw [Nat.mul_comm 4 k, pow_mul]
  let x := q ^ k
  change ((1 + x ^ 4) / 2).minFac % 8 = 1
  obtain ⟨a, ha⟩ := hq.pow (n := k)
  change x = 2 * a + 1 at ha
  have hx : 3 ≤ x := le_trans hq3 (Nat.le_self_pow (by omega : k ≠ 0) q)
  let N := (1 + x ^ 4) / 2
  have hrepr : 1 + x ^ 4 = 4 * (4*a^4 + 8*a^3 + 6*a^2 + 2*a) + 2 := by
    rw [ha]
    ring
  have hN : 2 * N = 1 + x ^ 4 := by dsimp [N]; omega
  have hlarge : 1 < N := by nlinarith [Nat.pow_le_pow_left hx 4]
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ N := Nat.minFac_dvd _
  have hp2 : 2 < p := by
    have := hp.two_le
    by_contra! h
    have hp' : p = 2 := by omega
    rw [hp'] at hd
    omega
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact (2 < p) := ⟨hp2⟩
  have hdiv : p ∣ 1 + x ^ 4 := hN ▸ hd.trans (dvd_mul_left _ _)
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  push_cast at hz
  have hfour : (x : ZMod p) ^ 4 = -1 := by linear_combination hz
  have hord : orderOf (x : ZMod p) = 2 ^ (2 + 1) :=
    orderOf_eq_prime_pow (by rw [show (2 : ℕ)^2 = 4 by decide, hfour]; exact ZMod.neg_one_ne_one)
      (by rw [pow_succ, pow_mul, show (2 : ℕ)^2 = 4 by decide, hfour]; norm_num)
  have hx0 : (x : ZMod p) ≠ 0 := by
    intro h
    simp [h] at hfour
  have hd8 := ZMod.orderOf_dvd_card_sub_one hx0
  rw [hord] at hd8
  change p % 8 = 1
  omega
