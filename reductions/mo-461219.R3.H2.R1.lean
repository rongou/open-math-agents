import OMAReductions.R_mo_461219_R3
-- Source: reductions/mo-461219.R3.lean
/-! Split the repunit divisor constraints by the order of the base modulo the prime. -/

namespace OMA.R_mo_461219_R3_H2_R1

open Finset

private theorem cyc {prime base exponent : ℕ}
    (divides : prime ∣ ∑ index ∈ range (exponent+1), base^index) :
    (base : ZMod prime) ^ (exponent + 1) = 1 := by
  have zero : (∑ index ∈ range (exponent+1), (base : ZMod prime)^index) = 0 := by
    simpa only [Nat.cast_sum,Nat.cast_pow] using (ZMod.natCast_eq_zero_iff _ prime).2 divides
  have geom := geom_sum_mul (base : ZMod prime) (exponent+1)
  rw [zero,zero_mul] at geom
  linear_combination -geom

private theorem rep_one {prime base exponent : ℕ} (one : base ≡ 1 [MOD prime])
    (divides : prime ∣ ∑ index ∈ range (exponent+1), base^index) : prime ∣ exponent+1 := by
  have hb : (base : ZMod prime) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ prime).mpr one
  have z := (ZMod.natCast_eq_zero_iff _ prime).2 divides
  apply (ZMod.natCast_eq_zero_iff (exponent + 1) prime).mp
  simpa only [Nat.cast_sum, Nat.cast_pow, hb, one_pow, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one] using z

def H1 : Prop := ∀ cofactor prime base exponent rest : ℕ,
  0 < cofactor → prime.Prime → (∀ factor : ℕ, factor.Prime → factor ∣ cofactor → factor ≤ prime) →
  prime ≤ cofactor → base.Prime → 2 ≤ exponent → 0 < rest → ¬ base ∣ rest →
  prime ∣ ∑ index ∈ range (exponent+1), base^index →
  base ≡ 1 [MOD prime] → prime ∣ exponent+1 → base ≠ prime →
  ((rest*base^exponent+1 = 2*(cofactor*prime) ∧ prime ∣ rest+base) ∨
   (rest*base^exponent = 2*(cofactor*prime)+1 ∧ rest ≡ base [MOD prime])) →
  (cofactor*prime*Nat.totient (2*(cofactor*prime)) ∣
    (∑ d ∈ (2*(cofactor*prime)-1).divisors, d)*(∑ d ∈ (2*(cofactor*prime)+1).divisors, d)) →
  (2*(cofactor*prime)-1).Prime

def H2 : Prop := ∀ cofactor prime base exponent rest : ℕ,
  0 < cofactor → prime.Prime → (∀ factor : ℕ, factor.Prime → factor ∣ cofactor → factor ≤ prime) →
  prime ≤ cofactor → base.Prime → 2 ≤ exponent → 0 < rest → ¬ base ∣ rest →
  prime ∣ ∑ index ∈ range (exponent+1), base^index →
  ¬ base ≡ 1 [MOD prime] → base ≠ prime →
  1 < orderOf (base : ZMod prime) → orderOf (base : ZMod prime) ∣ exponent + 1 →
  ((rest*base^exponent+1 = 2*(cofactor*prime) ∧ prime ∣ rest+base) ∨
   (rest*base^exponent = 2*(cofactor*prime)+1 ∧ rest ≡ base [MOD prime])) →
  (cofactor*prime*Nat.totient (2*(cofactor*prime)) ∣
    (∑ d ∈ (2*(cofactor*prime)-1).divisors, d)*(∑ d ∈ (2*(cofactor*prime)+1).divisors, d)) →
  (2*(cofactor*prime)-1).Prime

theorem main : H1 → H2 → OMA.R_mo_461219_R3.H2 := by
  intro h1 h2 cofactor prime base exponent rest apos pp maxi bound bp e2 rp fresh divides side cond
  have power := cyc divides
  have c : base ^ (exponent + 1) ≡ 1 [MOD prime] :=
    (ZMod.natCast_eq_natCast_iff _ _ prime).mp (by simpa only [Nat.cast_pow, Nat.cast_one] using power)
  have ne : base ≠ prime := by
    intro hb
    rw [hb] at c
    have z : prime^(exponent+1) ≡ 0 [MOD prime] :=
      (Nat.modEq_zero_iff_dvd).2 (dvd_pow_self prime (by omega))
    exact pp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (c.symm.trans z))
  by_cases one : base ≡ 1 [MOD prime]
  · exact h1 cofactor prime base exponent rest apos pp maxi bound bp e2 rp fresh divides
      one (rep_one one divides) ne side cond
  · have orderDvd := orderOf_dvd_of_pow_eq_one power
    have pos := Nat.pos_of_dvd_of_pos orderDvd (by omega : 0 < exponent + 1)
    have orderNe : orderOf (base : ZMod prime) ≠ 1 := by
      intro eq
      have hb := orderOf_eq_one_iff.mp eq
      exact one ((ZMod.natCast_eq_natCast_iff _ _ prime).mp (by simpa only [Nat.cast_one] using hb))
    exact h2 cofactor prime base exponent rest apos pp maxi bound bp e2 rp fresh divides
      one ne (by omega) orderDvd side cond

end OMA.R_mo_461219_R3_H2_R1
