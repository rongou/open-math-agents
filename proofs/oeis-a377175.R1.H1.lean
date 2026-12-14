-- oeis-a377175.R1.H1: u = -5/2 has order p-1 iff u^((p-1)/q) <> 1 for all primes q | p-1 (orderOf_eq_of_pow_and_pow_div_prime).
-- q = 2: Euler's criterion, IsSquare u <-> IsSquare (-10), and (-10|p) = chi4(p) chi8(p) (p|5) by quadratic reciprocity.
import OMAReductions.R_oeis_a377175_R1
import Mathlib

open OMA.S_oeis_a377175

namespace OMA.P_a377175

theorem two_ne (p : ℕ) [hF : Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hF.out Nat.prime_two).mp h')

theorem neg5_ne (p : ℕ) [hF : Fact p.Prime] (hp5 : p ≠ 5) : ((-5 : ℤ) : ZMod p) ≠ 0 := by
  intro h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have h1 : (p : ℤ) ∣ ((5 : ℕ) : ℤ) := by
    have := dvd_neg.mpr h
    simpa using this
  have h2 : p ∣ 5 := Int.natCast_dvd_natCast.mp h1
  exact hp5 ((Nat.prime_dvd_prime_iff_eq hF.out (by norm_num)).mp h2)

theorem neg10_ne (p : ℕ) [hF : Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) : ((-10 : ℤ) : ZMod p) ≠ 0 := by
  have : ((-10 : ℤ) : ZMod p) = 2 * ((-5 : ℤ) : ZMod p) := by push_cast; ring
  rw [this]
  exact mul_ne_zero (two_ne p hp2) (neg5_ne p hp5)

theorem keysq (p : ℕ) [hF : Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    IsSquare ((-10 : ℤ) : ZMod p) ↔ ¬ (p % 40 = 3 ∨ p % 40 = 17 ∨ p % 40 = 21 ∨ p % 40 = 27 ∨
      p % 40 = 29 ∨ p % 40 = 31 ∨ p % 40 = 33 ∨ p % 40 = 39) := by
  have hp := hF.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hm5 : p % 5 ≠ 0 := by
    intro h
    exact hp5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  rw [← legendreSym.eq_one_iff p (neg10_ne p hp2 hp5)]
  rw [show (-10 : ℤ) = (-1) * 2 * 5 by norm_num, legendreSym.mul, legendreSym.mul,
    legendreSym.at_neg_one hp2, legendreSym.at_two hp2]
  have i5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h5 : legendreSym p 5 = legendreSym 5 p := by
    have := legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p) (by norm_num) hp2
    exact_mod_cast this
  rw [h5, legendreSym.mod 5 (p : ℤ), ZMod.χ₄_nat_eq_if_mod_four, ZMod.χ₈_nat_eq_if_mod_eight]
  have e5 : (p : ℤ) % ((5 : ℕ) : ℤ) = ((p % 40 % 5 : ℕ) : ℤ) := by push_cast; omega
  rw [e5, ← Nat.mod_mod_of_dvd p (show 2 ∣ 40 by norm_num), ← Nat.mod_mod_of_dvd p (show 4 ∣ 40 by norm_num),
    ← Nat.mod_mod_of_dvd p (show 8 ∣ 40 by norm_num)]
  have hc : p % 40 = 1 ∨ p % 40 = 3 ∨ p % 40 = 7 ∨ p % 40 = 9 ∨ p % 40 = 11 ∨ p % 40 = 13 ∨
      p % 40 = 17 ∨ p % 40 = 19 ∨ p % 40 = 21 ∨ p % 40 = 23 ∨ p % 40 = 27 ∨ p % 40 = 29 ∨
      p % 40 = 31 ∨ p % 40 = 33 ∨ p % 40 = 37 ∨ p % 40 = 39 := by omega
  generalize p % 40 = r at hc ⊢
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

theorem usq (p : ℕ) [hF : Fact p.Prime] (hp2 : p ≠ 2) (u : ZMod p) (hu : 2 * u = ((-5 : ℤ) : ZMod p)) :
    IsSquare u ↔ IsSquare ((-10 : ℤ) : ZMod p) := by
  have h2 := two_ne p hp2
  push_cast at hu ⊢
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨2 * s, by linear_combination (-2) * hu⟩
  · rintro ⟨r, hr⟩
    refine ⟨r * 2⁻¹, ?_⟩
    have h4 : 4 * u = r * r := by linear_combination 2 * hu + hr
    field_simp
    linear_combination h4

theorem z2 : ∀ v : ZMod 2, 2 * v ≠ ((-5 : ℤ) : ZMod 2) := by decide

theorem z5 : ∀ v : ZMod 5, 2 * v = ((-5 : ℤ) : ZMod 5) → v = 0 := by decide

theorem o5 : orderOf (0 : ZMod 5) = 0 :=
  orderOf_eq_zero_iff'.mpr (fun n hn => by rw [zero_pow hn.ne']; decide)

end OMA.P_a377175

open OMA.P_a377175 in
theorem OMA.solution : OMA.R_oeis_a377175_R1.H1 := by
  intro p
  beta_reduce
  constructor
  · rintro ⟨hp, u, hu, hord⟩
    have hF : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact z2 u hu
    have hp5 : p ≠ 5 := by
      rintro rfl
      rw [z5 u hu, o5] at hord
      norm_num at hord
    refine ⟨⟨hp, hp2, hp5⟩, ?_⟩
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hu0 : u ≠ 0 := by
      intro h; rw [h, mul_zero] at hu; exact neg5_ne p hp5 hu.symm
    intro q hq hb
    by_cases hq2 : q = 2
    · subst hq2
      simp only [if_true] at hb
      have hlt : p / 2 < orderOf u := by rw [hord]; omega
      have hne1 := pow_ne_one_of_lt_orderOf (by omega : p / 2 ≠ 0) hlt
      apply hne1
      rw [← ZMod.euler_criterion p hu0, usq p hp2 u hu, keysq p hp2 hp5]
      exact hb
    · simp only [if_neg hq2] at hb
      obtain ⟨hdvd, hpow⟩ := hb
      have hk0 : (p - 1) / q ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hq.pos).ne'
      have hklt : (p - 1) / q < orderOf u := by
        rw [hord]; exact Nat.div_lt_self (by omega) hq.one_lt
      apply pow_ne_one_of_lt_orderOf hk0 hklt
      have h2k : (2 : ZMod p) ^ ((p - 1) / q) ≠ 0 := pow_ne_zero _ (two_ne p hp2)
      have e : ((-5 : ℤ) : ZMod p) = 2 * u := hu.symm
      push_cast at e
      rw [e, mul_pow] at hpow
      have := mul_left_cancel₀ h2k (hpow.trans (mul_one _).symm)
      exact this
  · rintro ⟨⟨hp, hp2, hp5⟩, hgood⟩
    have hF : Fact p.Prime := ⟨hp⟩
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have h2 := two_ne p hp2
    set u : ZMod p := ((-5 : ℤ) : ZMod p) * 2⁻¹ with hudef
    have hu : 2 * u = ((-5 : ℤ) : ZMod p) := by
      rw [hudef, mul_comm, mul_assoc, inv_mul_cancel₀ h2, mul_one]
    have hu0 : u ≠ 0 := by
      intro h; rw [h, mul_zero] at hu; exact neg5_ne p hp5 hu.symm
    refine ⟨hp, u, hu, ?_⟩
    apply orderOf_eq_of_pow_and_pow_div_prime (by omega) (ZMod.pow_card_sub_one_eq_one hu0)
    intro q hq hdvd hpow
    by_cases hq2 : q = 2
    · subst hq2
      have hb := hgood 2 Nat.prime_two
      simp only [if_true, not_not] at hb
      have hsq : IsSquare u := by
        rw [ZMod.euler_criterion p hu0, show p / 2 = (p - 1) / 2 by omega]
        exact hpow
      rw [usq p hp2 u hu, keysq p hp2 hp5] at hsq
      exact hsq hb
    · have hb := hgood q hq
      simp only [if_neg hq2] at hb
      apply hb
      refine ⟨hdvd, ?_⟩
      have e : (-5 : ZMod p) = 2 * u := by rw [hu]; push_cast; ring
      rw [e, mul_pow, hpow, mul_one]
