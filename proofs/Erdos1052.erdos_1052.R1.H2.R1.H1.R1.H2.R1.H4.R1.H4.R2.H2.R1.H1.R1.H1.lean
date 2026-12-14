import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

-- MBMMurad registered this exponent branch. FactorDB records the factor of
-- 11^64+1 at https://factordb.com/index.php?id=1000000000017210397.
-- The Lucas certificates and divisibility calculations below are kernel-checked.
namespace Whalen11Exponent64

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem prime_156901 : Nat.Prime 156901 := by norm_num

set_option maxHeartbeats 1500000 in
private theorem prime_46146251 : Nat.Prime 46146251 := by
  refine lucas_primality 46146251 (6 : ZMod 46146251) ?_ (fun r hr hd => ?_)
  · rw [show 46146251 - 1 = 46146250 by norm_num]
    reduce_mod_char
  · have e : 46146251 - 1 = [2^1, 5^4, 19^1, 29^1, 67^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show (46146251 - 1) / 2 = 23073125 by norm_num]
      have hpow : (6 : ZMod 46146251) ^ 23073125 = (46146250 : ZMod 46146251) := by reduce_mod_char
      rw [hpow]
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show (46146251 - 1) / 5 = 9229250 by norm_num]
      have hpow : (6 : ZMod 46146251) ^ 9229250 = (35257773 : ZMod 46146251) := by reduce_mod_char
      rw [hpow]
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show (46146251 - 1) / 19 = 2428750 by norm_num]
      have hpow : (6 : ZMod 46146251) ^ 2428750 = (8443714 : ZMod 46146251) := by reduce_mod_char
      rw [hpow]
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show (46146251 - 1) / 29 = 1591250 by norm_num]
      have hpow : (6 : ZMod 46146251) ^ 1591250 = (9858143 : ZMod 46146251) := by reduce_mod_char
      rw [hpow]
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show (46146251 - 1) / 67 = 688750 by norm_num]
      have hpow : (6 : ZMod 46146251) ^ 688750 = (21239450 : ZMod 46146251) := by reduce_mod_char
      rw [hpow]
      decide

set_option maxHeartbeats 1500000 in
private theorem prime_316955440822738177 : Nat.Prime 316955440822738177 := by
  refine lucas_primality 316955440822738177 (5 : ZMod 316955440822738177) ?_ (fun r hr hd => ?_)
  · rw [show 316955440822738177 - 1 = 316955440822738176 by norm_num]
    reduce_mod_char
  · have e : 316955440822738177 - 1 = [2^8, 3^2, 19^1, 156901^1, 46146251^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show (316955440822738177 - 1) / 2 = 158477720411369088 by norm_num]
      have hpow : (5 : ZMod 316955440822738177) ^ 158477720411369088 = (316955440822738176 : ZMod 316955440822738177) := by reduce_mod_char
      rw [hpow]
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show (316955440822738177 - 1) / 3 = 105651813607579392 by norm_num]
      have hpow : (5 : ZMod 316955440822738177) ^ 105651813607579392 = (114895156567427293 : ZMod 316955440822738177) := by reduce_mod_char
      rw [hpow]
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show (316955440822738177 - 1) / 19 = 16681865306459904 by norm_num]
      have hpow : (5 : ZMod 316955440822738177) ^ 16681865306459904 = (13061122014418244 : ZMod 316955440822738177) := by reduce_mod_char
      rw [hpow]
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_156901).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show (316955440822738177 - 1) / 156901 = 2020098283776 by norm_num]
      have hpow : (5 : ZMod 316955440822738177) ^ 2020098283776 = (137081535830275410 : ZMod 316955440822738177) := by reduce_mod_char
      rw [hpow]
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_46146251).mp (hr.dvd_of_dvd_pow hrx)
      subst r
      rw [show (316955440822738177 - 1) / 46146251 = 6868498176 by norm_num]
      have hpow : (5 : ZMod 316955440822738177) ^ 6868498176 = (20192064351579514 : ZMod 316955440822738177) := by reduce_mod_char
      rw [hpow]
      decide

private theorem factor_divides : 316955440822738177 ∣ 1 + 11 ^ 64 := by decide +kernel

private theorem odd_component_divides {n r m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hrn : r ∣ n) (hm : Nat.Coprime m 2)
    (hd : m ∣ 1 + r ^ n.factorization r) : m ∣ n := by
  have hrmem := Nat.mem_primeFactors.mpr ⟨hr, hrn, h.2.ne'⟩
  have hprod := hd.trans (Finset.dvd_prod_of_mem (fun t => 1 + t ^ n.factorization t) hrmem)
  rw [prod_eq_two_mul h] at hprod
  exact hm.dvd_of_dvd_mul_left hprod

private theorem simple {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hp : p.Prime) (h2 : p ≠ 2) (h11 : p ≠ 11) (hpn : p ∣ n) :
    n.factorization p = 1 := by
  have hp0 := hp.factorization_pos_of_dvd h.2.ne' hpn
  have hhi : ¬2 ≤ n.factorization p := fun hi =>
    h11 ((hu p).mp ⟨hp, h2, (hp.pow_dvd_iff_le_factorization h.2.ne').mpr hi⟩)
  omega

private theorem from_simple {n r m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hrn : r ∣ n) (he : n.factorization r = 1)
    (hm : Nat.Coprime m 2) (hd : m ∣ 1 + r) : m ∣ n :=
  odd_component_divides h hr hrn hm (by simpa only [he,pow_one] using hd)

private theorem cascade {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 128 = 64)
    (hq : q.Prime) (hc : q.Coprime 2) (hq2 : q ≠ 2) (hq11 : q ≠ 11)
    (hd : q ∣ 1+11^64) (h251 : 251 ∣ 1+q) : False := by
  have h11 : 11 ∣ n := (show 11 ∣ 11^2 by decide).trans (((hu 11).mpr rfl).2.2)
  have hforce := hd.trans (one_add_pow_dvd_of_odd_mul (e0 := 64) he)
  have hqn : q ∣ n := odd_component_divides (m := q) h (by norm_num : Nat.Prime 11) h11 hc hforce
  have eq := simple h hu hq hq2 hq11 hqn
  have h251n := from_simple (m := 251) h hq hqn eq (by decide) h251
  have e251 := simple h hu (by norm_num : Nat.Prime 251) (by decide) (by decide) h251n
  have h9 := from_simple (m := 3^2) h (by norm_num : Nat.Prime 251) h251n e251 (by decide) (by decide)
  exact (by decide : (3 : ℕ) ≠ 11) ((hu 3).mp ⟨Nat.prime_three, by decide, h9⟩)

private theorem successor_factor : 251 ∣ 1+316955440822738177 := by decide +kernel

theorem no_candidate {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 128 = 64) : False :=
  cascade h hu he prime_316955440822738177 (by decide +kernel) (by decide)
    (by decide) factor_divides successor_factor

end Whalen11Exponent64

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h hu he _ _ _ _ _ _ _ _
  exact (Whalen11Exponent64.no_candidate h hu he).elim
