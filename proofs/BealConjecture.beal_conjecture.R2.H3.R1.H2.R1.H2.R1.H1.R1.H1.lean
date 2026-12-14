import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

private lemma prime_mod5 {p v d t : ℕ} [Fact p.Prime] (hcop : d.Coprime v) (h5d : ¬ 5 ∣ d)
    (heq : 5 * v ^ 4 + d * (10 * v ^ 3 + 10 * v ^ 2 * d + 5 * v * d ^ 2 + d ^ 3) = t ^ 3)
    (hpt : p ∣ t) : p % 5 = 1 := by
  have hp : p.Prime := Fact.out
  have hpt3 : p ∣ t ^ 3 := dvd_pow hpt (by decide : 3 ≠ 0)
  have hnpd : ¬ p ∣ d := fun hpd => by
    have hp5v : p ∣ 5 * v ^ 4 :=
      (Nat.dvd_add_left (dvd_mul_of_dvd_left hpd _)).mp (heq.symm ▸ hpt3)
    rcases hp.dvd_mul.mp hp5v with hp5 | hpv4
    · exact h5d (((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hp5) ▸ hpd)
    · exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd (hp.dvd_of_dvd_pow hpv4))
  have hnpv : ¬ p ∣ v := fun hpv => by
    have hrew : t ^ 3 = d ^ 4 + v * (5 * v ^ 3 + 10 * v ^ 2 * d + 10 * v * d ^ 2 + 5 * d ^ 3) := by
      rw [← heq]; ring
    exact hnpd (hp.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_mul_of_dvd_left hpv _)).mp (hrew ▸ hpt3)))
  have hv0 : (v : ZMod p) ≠ 0 := fun h => hnpv ((ZMod.natCast_eq_zero_iff v p).mp h)
  have hd0 : (d : ZMod p) ≠ 0 := fun h => hnpd ((ZMod.natCast_eq_zero_iff d p).mp h)
  have hpowN : (v + d) ^ 5 = v ^ 5 + d * t ^ 3 := by rw [← heq]; ring
  have hpow5 : ((v : ZMod p) + (d : ZMod p)) ^ 5 = (v : ZMod p) ^ 5 := by
    have hZ : (((v + d) ^ 5 : ℕ) : ZMod p) = ((v ^ 5 + d * t ^ 3 : ℕ) : ZMod p) :=
      congrArg (Nat.cast : ℕ → ZMod p) hpowN
    have ht0 : (t : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff t p).mpr hpt
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ht0, zero_pow (by decide : 3 ≠ 0),
      mul_zero, add_zero] using hZ
  set x : ZMod p := ((v : ZMod p) + (d : ZMod p)) * (v : ZMod p)⁻¹
  have hx5 : x ^ 5 = 1 := by
    dsimp only [x]; rw [mul_pow, inv_pow, hpow5, mul_inv_cancel₀ (pow_ne_zero 5 hv0)]
  have hx1 : x ≠ 1 := fun h => by
    have hmul : ((v : ZMod p) + (d : ZMod p)) * (v : ZMod p)⁻¹ * (v : ZMod p) = 1 * (v : ZMod p) :=
      congrArg (· * (v : ZMod p)) h
    rw [mul_assoc, inv_mul_cancel₀ hv0, mul_one, one_mul] at hmul
    exact hd0 (add_left_cancel (hmul.trans (add_zero _).symm))
  have hx0 : x ≠ 0 := fun h => by rw [h, zero_pow (by decide : 5 ≠ 0)] at hx5; exact zero_ne_one hx5
  have hord : orderOf x = 5 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp (orderOf_dvd_of_pow_eq_one hx5) with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hx1
    · exact h
  have hdvd : 5 ∣ p - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hx0
  obtain ⟨k, hk⟩ := hdvd
  have := hp.two_le; omega

private lemma mod10_of_primes {n : ℕ} (hn : 0 < n)
    (h : ∀ p, p.Prime → p ∣ n → p % 5 = 1) : n % 10 = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases (by omega : n = 1 ∨ 1 < n) with rfl | h1
    · rfl
    · obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      have hp5 := h p hp (dvd_mul_right p m)
      have hp10 : p % 10 = 1 := by have := hp.eq_two_or_odd; omega
      have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hn; omega
      have hlt : m < p * m := by have := Nat.mul_le_mul_right m hp.two_le; omega
      have hm10 : m % 10 = 1 := ih m hlt hm0 fun q hq hqm => h q hq (dvd_mul_of_dvd_right hqm p)
      rw [Nat.mul_mod, hp10, hm10]

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro v d t hv _ hcop h5d heq
  have hpr : ∀ p : ℕ, p.Prime → p ∣ t → p % 5 = 1 := fun p hp hpt =>
    @prime_mod5 p v d t ⟨hp⟩ hcop h5d heq hpt
  have ht5 : 5 ≤ t ^ 3 := by have := pow_pos hv 4; omega
  have ht1 : 1 < t := by
    by_contra h
    rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> norm_num at ht5
  have ht10 : t % 10 = 1 := mod10_of_primes (by omega) hpr
  exact ⟨hpr, ht10, by omega⟩
