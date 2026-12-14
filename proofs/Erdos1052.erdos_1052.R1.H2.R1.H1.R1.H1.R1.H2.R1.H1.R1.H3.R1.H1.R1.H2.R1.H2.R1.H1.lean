import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1
-- The class is empty, so A = 0 works: a is an odd multiple of 488, so 2^488 + 1 divides 2^a + 1.
-- Forced simple primes of n: 43 <- 257 (prime factor of 2^488 + 1); 172636312987669081431188969748662793231505794059 <- 1035817877926014488587133818491976759389034764353 (prime factor of 2^488 + 1).
-- Contradiction: 11 divides both 43 + 1 and 172636312987669081431188969748662793231505794059 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

/-- Modular exponentiation by repeated squaring, with fuel. -/
def Pm (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, e => if e = 0 then 1 else Pm a m f (e / 2) ^ 2 * a ^ (e % 2) % m

theorem PmOk (a m : ℕ) : ∀ f e, e < 2 ^ f → Pm a m f e % m = a ^ e % m := by
  intro f
  induction f with
  | zero => intro e h; simp at h; simp [h, Pm]
  | succ f ih =>
    intro e h
    rw [Pm]
    split_ifs with h0
    · simp [h0]
    rw [Nat.mod_mod, Nat.mul_mod, Nat.pow_mod (Pm a m f (e / 2)), ih _ (by rw [pow_succ] at h; omega),
      ← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul, ← pow_add, Nat.div_add_mod']

/-- Lucas primality test, `p - 1` given as a list of primes with multiplicity; the powers are
computed by the kernel with `Pm`. -/
theorem Luc (p a : ℕ) (l : List ℕ) (e : p - 1 = l.prod) (hl : ∀ q ∈ l, q.Prime)
    (h : Pm a p p (p - 1) % p = 1 ∧ ∀ q ∈ l, Pm a p p ((p - 1) / q) % p ≠ 1) : p.Prime := by
  have hp : p ≠ 1 := by rintro rfl; have := h.1; omega
  have k : ∀ n ≤ p, ((a : ZMod p) ^ n = 1 ↔ Pm a p p n % p = 1) := by
    intro n hn
    rw [PmOk a p p n (by have : p < 2 ^ p := Nat.lt_two_pow_self; omega), ← Nat.one_mod_eq_one.2 hp,
      ← ZMod.natCast_eq_natCast_iff']
    simp
  refine lucas_primality p a ((k _ (by omega)).2 h.1) fun q hq hd => ?_
  rw [e] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).1 hd
  rw [(Nat.prime_dvd_prime_iff_eq hq (hl x hx)).1 hqx, Ne, k _ ((Nat.div_le_self _ _).trans (by omega))]
  exact h.2 x hx

theorem P1 : Nat.Prime 41088989 := Luc _ 2 [2, 2, 10272247] (by norm_num) (by norm_num) (by decide +kernel)

theorem P2 : Nat.Prime 23913791599 := Luc _ 3 [2, 3, 97, 41088989] (by norm_num) (by simp [P1] <;> norm_num) (by decide +kernel)

theorem P3 : Nat.Prime 30003977429 := Luc _ 2 [2, 2, 107, 1051, 66701] (by norm_num) (by norm_num) (by decide +kernel)

theorem P4 : Nat.Prime 39654649898881 := Luc _ 11 [2, 2, 2, 2, 2, 2, 2, 3, 5, 17, 103, 11795239] (by norm_num) (by norm_num) (by decide +kernel)

theorem P5 : Nat.Prime 406910649418155548474076559 := Luc _ 3 [2, 3, 3, 19, 30003977429, 39654649898881] (by norm_num) (by simp [P3, P4] <;> norm_num) (by decide +kernel)

theorem P6 : Nat.Prime 1035817877926014488587133818491976759389034764353 := Luc _ 3 [2, 2, 2, 2, 2, 2, 23, 29, 61, 40879, 23913791599, 406910649418155548474076559] (by norm_num) (by simp [P2, P5] <;> norm_num) (by decide +kernel)

theorem P7 : Nat.Prime 29039512946627 := Luc _ 2 [2, 7, 13, 13, 7043, 1742677] (by norm_num) (by norm_num) (by decide +kernel)

theorem P8 : Nat.Prime 132025508897 := Luc _ 3 [2, 2, 2, 2, 2, 43, 1187, 80833] (by norm_num) (by norm_num) (by decide +kernel)

theorem P9 : Nat.Prime 34905874893880942231853 := Luc _ 2 [2, 2, 11, 13, 20327, 22739, 132025508897] (by norm_num) (by simp [P8] <;> norm_num) (by decide +kernel)

theorem P10 : Nat.Prime 981624360245576690649742817048370330199387 := Luc _ 2 [2, 3, 103, 1567, 29039512946627, 34905874893880942231853] (by norm_num) (by simp [P7, P9] <;> norm_num) (by decide +kernel)

theorem P11 : Nat.Prime 151170151477818810360060393825449030850705599 := Luc _ 11 [2, 7, 11, 981624360245576690649742817048370330199387] (by norm_num) (by simp [P10] <;> norm_num) (by decide +kernel)

theorem P12 : Nat.Prime 172636312987669081431188969748662793231505794059 := Luc _ 2 [2, 571, 151170151477818810360060393825449030850705599] (by norm_num) (by simp [P11] <;> norm_num) (by decide +kernel)

/-- `a` is not an odd multiple of `488` when a power of `3` is the only repeated odd prime power. -/
theorem k_d488 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 488 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 488 = (2 ^ 200) ^ 2 * 2 ^ 88 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 2 * 2 ^ 88 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g257 : 257 ∈ P :=
    S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
  have g43 : 43 ∈ P :=
    S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 (by norm_num)
  have g1035817877926014488587133818491976759389034764353 : 1035817877926014488587133818491976759389034764353 ∈ P :=
    S2 1035817877926014488587133818491976759389034764353 P6 (by norm_num) (hnz (by norm_num)) (R 1035817877926014488587133818491976759389034764353 (by norm_num))
  have g172636312987669081431188969748662793231505794059 : 172636312987669081431188969748662793231505794059 ∈ P :=
    S1 172636312987669081431188969748662793231505794059 P12 (by norm_num) (hnz (by norm_num)) 1035817877926014488587133818491976759389034764353 g1035817877926014488587133818491976759389034764353 (by norm_num)
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 43 g43 172636312987669081431188969748662793231505794059 g172636312987669081431188969748662793231505794059 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, fun n h hiff _ _ _ _ hcls _ _ _ _ => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans ((hiff 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have hD : n.factorization 2 % (2 * 488) = 488 := by
    rw [ha]
    exact hcls
  exact OMA.Helpers.k_d488 hP E (two_pow_add_one_dvd_of_odd_mul (d := 488) hD)
