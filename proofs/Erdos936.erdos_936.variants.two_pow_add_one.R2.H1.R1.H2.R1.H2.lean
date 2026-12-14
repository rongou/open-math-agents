import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1
import Mathlib

/-! Prime divisors larger than three of the complementary factor exceed the exponent prime. -/

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1.H2 := by
  intro p t hp _ ht ht3 hdiv
  letI : Fact t.Prime := ⟨ht⟩
  have ht2 : ¬t ∣ 2 := by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  have htwo : (2 : ZMod t) ≠ 0 :=
    fun h => ht2 ((ZMod.natCast_eq_zero_iff 2 t).1 h)
  have hsub : 2 ^ p ≤ 2 ^ (2 * p) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpoly := (ZMod.natCast_eq_zero_iff _ t).2 hdiv
  simp only [Nat.cast_add, Nat.cast_sub hsub, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hpoly
  rw [show 2 * p = p * 2 by omega, pow_mul] at hpoly
  have hp3 : (2 : ZMod t) ^ (3 * p) = -1 := by
    rw [show 3 * p = p * 3 by omega, pow_mul]
    linear_combination ((2 : ZMod t) ^ p + 1) * hpoly
  have hp6 : (2 : ZMod t) ^ (6 * p) = 1 := by
    rw [show 6 * p = (3 * p) * 2 by omega, pow_mul, hp3]
    ring
  by_contra! htp
  have hord := ZMod.orderOf_dvd_card_sub_one htwo
  have hcop : (orderOf (2 : ZMod t)).Coprime p := by
    apply (hp.coprime_iff_not_dvd.2 ?_).symm
    intro h
    have := Nat.le_of_dvd (by omega : 0 < t - 1) (h.trans hord)
    omega
  have hp6' : (2 : ZMod t) ^ 6 = 1 :=
    orderOf_dvd_iff_pow_eq_one.1 (hcop.dvd_of_dvd_mul_right (orderOf_dvd_of_pow_eq_one hp6))
  have hsquare : ((2 : ZMod t) ^ 3) ^ 2 = (1 : ZMod t) ^ 2 := by
    simpa only [← pow_mul, one_pow] using hp6'
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsquare with hpos | hneg
  · rw [pow_mul, hpos, one_pow] at hp3
    exact ht2 ((ZMod.natCast_eq_zero_iff 2 t).1 (by linear_combination hp3))
  · have hd9 : t ∣ 3 ^ 2 :=
      (ZMod.natCast_eq_zero_iff _ t).1 (by push_cast; linear_combination hneg)
    have := Nat.le_of_dvd (by decide : 0 < 3) (ht.dvd_of_dvd_pow hd9)
    omega
