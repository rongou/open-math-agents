import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1

/-! Prime divisors of the seed are classified by the multiplicative order of two. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H3_R1.H1 := by
  intro r hr hprime hlarge p hp hd
  let : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hz
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : 4*r ≠ 0), zero_add] at hz
    exact one_ne_zero hz
  have hneg : (2 : ZMod p)^(4*r) = -1 := by linear_combination hz
  have hfull : (2 : ZMod p)^(8*r) = 1 := by
    rw [show 8*r = (4*r)*2 by ring, pow_mul, hneg]
    norm_num
  let d := orderOf (2 : ZMod p)
  obtain ⟨k, hk⟩ : d ∣ 8*r := orderOf_dvd_of_pow_eq_one hfull
  have hodd : Odd k := by
    by_contra hn
    obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hn
    have half : 4*r = d*t := by rw [ht, Nat.mul_add] at hk; omega
    have hone : (2 : ZMod p)^(4*r) = 1 := by
      rw [half, pow_mul, show (2 : ZMod p)^d = 1 from pow_orderOf_eq_one _, one_pow]
    rw [hone] at hz
    exact htwo (by linear_combination hz)
  have hc : k.Coprime 8 := hodd.coprime_two_right.pow_right 3
  have hkr : k ∣ r := hc.dvd_of_dvd_mul_left ⟨d, by simpa [Nat.mul_comm] using hk⟩
  rcases (Nat.dvd_prime hprime).mp hkr with h | h
  · right
    rw [hk, h, Nat.mul_one]
    exact ZMod.orderOf_dvd_card_sub_one htwo
  · left
    have he : d = 8 := by
      rw [h] at hk
      exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < r) hk.symm
    obtain ⟨t, ht⟩ := hr
    have hexp : 4*r = 8*t+4 := by omega
    rw [hexp, pow_add, ← he, pow_mul, show (2 : ZMod p)^d = 1 from pow_orderOf_eq_one _,
      one_pow, one_mul] at hz
    have h17 : p ∣ 17 := (ZMod.natCast_eq_zero_iff _ _).1 (by norm_num at hz ⊢; exact hz)
    exact ((Nat.dvd_prime (by decide : Nat.Prime 17)).mp h17).resolve_left hp.ne_one
