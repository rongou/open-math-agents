import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.FieldTheory.Finite.Basic

/-! A primality certificate for the factor of 2 ^ 596 + 1 forced by unitary balance. -/

namespace Erdos1052Certificate596

-- Binary powering, reducing after each exponent bit.
def q0 (m b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, e => (q0 m b k (e / 2) ^ 2 * b ^ (e % 2)) % m

def q1 (m b e : ℕ) : ℕ := q0 m b (e.log2 + 1) e

lemma q2 (m b k e : ℕ) (h : e < 2 ^ k) :
    q0 m b k e ≡ b ^ e [MOD m] := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    subst e
    simpa [q0] using Nat.mod_modEq 1 m
  | succ k ih =>
    have hhalf : e / 2 < 2 ^ k := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
      simpa [pow_succ] using h
    apply (Nat.mod_modEq _ _).trans
    have hr := ((ih _ hhalf).pow 2).mul_right (b ^ (e % 2))
    rwa [← pow_mul, ← pow_add, show e / 2 * 2 + e % 2 = e by omega] at hr

lemma q3 {m p b e : ℕ} (hp : p ∣ m) :
    (q1 m b e : ZMod p) = (b : ZMod p) ^ e := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff]
  exact (q2 _ _ _ _ Nat.lt_log2_self).of_dvd hp

-- The witness has order f modulo every prime divisor p of n. Thus f divides
-- p - 1, which contradicts the least prime divisor bound if n is composite.
lemma q4 (n b f : ℕ) (factors : List ℕ)
    (hn : 1 < n) (hf : 0 < f) (hsize : n < f ^ 2)
    (hprod : factors.prod = f) (hprimes : ∀ q ∈ factors, Nat.Prime q)
    (hpow : q1 n b f = 1)
    (hcop : ∀ q ∈ factors, Nat.Coprime (q1 n b (f / q) - 1) n) :
    n.Prime := by
  by_contra hc
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpn : p ∣ n := Nat.minFac_dvd n
  let : Fact p.Prime := ⟨hp⟩
  have hbf : (b : ZMod p) ^ f = 1 := by
    rw [← q3 hpn, hpow, Nat.cast_one]
  have hord : orderOf (b : ZMod p) = f := by
    apply orderOf_eq_of_pow_and_pow_div_prime hf hbf
    intro q hq hqf heq
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun r hr => Nat.prime_iff.mp (hprimes r hr)) (hprod.symm ▸ hqf)
    have he : (1 : ℕ) ≡ q1 n b (f / q) [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      rw [Nat.cast_one, q3 hpn, heq]
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes (hcop q hmem) he.dvd' hpn)
  have hb : (b : ZMod p) ≠ 0 := by
    intro hz
    simp [hz, zero_pow hf.ne'] at hbf
  have hdiv := ZMod.orderOf_dvd_card_sub_one hb
  rw [hord] at hdiv
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdiv
  have hs : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hc
  exact (not_lt_of_ge hs) (hsize.trans_le (Nat.pow_le_pow_left (by omega : f ≤ p) 2))

lemma q5 : Nat.Prime 25781083 := by
  apply q4 _ 10221734 116131 [116131]
  case hprimes => norm_num [List.forall_mem_cons]
  all_goals decide +kernel

lemma q6 : Nat.Prime 184481113 := by
  apply q4 _ 154819136 207749 [83, 2503]
  case hprimes => norm_num [List.forall_mem_cons]
  all_goals decide +kernel

lemma q7 : Nat.Prime 231769777 := by
  apply q4 _ 93023268 18643 [103, 181]
  case hprimes => norm_num [List.forall_mem_cons]
  all_goals decide +kernel

lemma q8 : Nat.Prime 616318177 := by
  apply q4 _ 532221041 173513 [167, 1039]
  case hprimes => norm_num [List.forall_mem_cons]
  all_goals decide +kernel

lemma q9 : Nat.Prime 487824887233 := by
  apply q4 _ 139790202040 31367341 [1091, 28751]
  case hprimes => norm_num [List.forall_mem_cons]
  all_goals decide +kernel

-- This factor equals (2 ^ 148 + 1) / 17.
set_option maxRecDepth 4096 in
lemma q10 : Nat.Prime 20988936657440586486151264256610222593863921 := by
  apply q4 _ 13738080689676903684777657629133716523677398 7338052486939766803441
    [577, 673, 38737, 487824887233]
  case hprimes =>
    simp only [List.forall_mem_cons, q9]
    norm_num
  all_goals decide +kernel

def q11 : ℕ := (2 ^ 596 + 1) / 17

def q12 : ℕ := 16 * 257 * (2 ^ 296 - 1) / 17

-- Raising 37 to the complementary cofactor gives the witness of order q12.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma q13 : q11.Prime := by
  apply q4 q11 (q1 q11 37 ((q11 - 1) / q12)) q12
    [2, 2, 2, 2, 3, 5, 149, 223, 257, 593, 1777, 25781083, 184481113, 231769777,
      616318177, 20988936657440586486151264256610222593863921]
  case hprimes =>
    simp only [List.forall_mem_cons, q5, q6,
      q7, q8, q10]
    decide +kernel
  all_goals decide +kernel

end Erdos1052Certificate596

open Erdos1052Certificate596
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hrepeated _ _ _ _ ha _ _ _ _ _ _ hsmall _ _ _ _
  exfalso
  have hn0 : n ≠ 0 := hn.2.ne'
  have force {p q : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hq : q.Prime) (hq2 : q ≠ 2)
      (hd : q ∣ p ^ n.factorization p + 1) : q ∣ n := by
    have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
    have hterm := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hmem
    rw [prod_eq_two_mul hn] at hterm
    rw [Nat.add_comm] at hd
    exact (hq.dvd_mul.mp (hd.trans hterm)).resolve_left
      (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
  have hQn : q11 ∣ n := by
    apply force Nat.prime_two (two_dvd_of_isUnitaryPerfect hn) q13 (by decide +kernel)
    rw [Nat.factorization_def n Nat.prime_two]
    exact (show q11 ∣ 2 ^ 596 + 1 by decide +kernel).trans
      (two_pow_add_one_dvd_of_odd_mul (d := 596) ha)
  have hone : n.factorization q11 = 1 := by
    have hpos := q13.factorization_pos_of_dvd hn0 hQn
    have hlt : ¬ 2 ≤ n.factorization q11 := by
      intro htwo
      have heq := (hrepeated q11).mp ⟨q13, by decide +kernel,
        (q13.pow_dvd_iff_le_factorization hn0).mpr htwo⟩
      exact (by decide +kernel : q11 ≠ 3) heq
    omega
  have h83 : 83 ∣ n := by
    apply force q13 hQn (by norm_num) (by decide)
    rw [hone, pow_one]
    decide +kernel
  exact absurd (hsmall 83 (by norm_num) (by decide) h83) (by decide +kernel)
