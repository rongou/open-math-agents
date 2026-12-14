import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib


-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1
-- Splits step H1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1 (3 is the only repeated odd prime of n, its exponent is 13,
-- a = padicValNat 2 n >= 262 is odd, the parent's sieve conditions, and some prime q in [401, 3613] of the
-- 215-prime survivor list S divides a) by killing 128 of the 215 primes of S.
--
-- Notation as in the parent files: P = the simple odd primes of n, balance equation
--   (2^a + 1)(1 + 3^13) prod_P (p + 1) = 2^(a+1) 3^13 prod_P p.
-- As a is odd, a prime q dividing a makes a an odd multiple of q, so 2^q + 1 divides 2^a + 1
-- (odd_mul_of_dvd_odd, two_pow_add_one_dvd_of_odd_mul: shared lemmas of the parents).
--
-- PROVED BELOW, no hypothesis needed:
--   gbk_<q>: for each of 128 primes q of S, q does not divide a.  The chain starts at a prime r of 2^q + 1
--     taken from the known factorizations of 2^q + 1 (factordb), re-checked by divisibility in Lean (kernel
--     arithmetic), or at the forced prime 398581 of 1 + 3^13 = 4 * 398581; odd primes other than 3 of p + 1 for a
--     simple p are simple again; each chain ends in a square dividing some p + 1 or 2^a + 1 (44),
--     or a prime with two sources (84).  Primes below 10^8 are checked by norm_num, larger ones by a
--     Lucas (Pratt) certificate (gb_lucas_cert, from Mathlib lucas_primality; powers evaluated by reduce_mod_char).
--   gbc_<i>, gb_killS: the case split over the killed primes.
--
-- R = the 87 primes of S left open: 401, 409, 457, 487, 503, 593, 613, 619, 701, 739, 827, 857, 1031, 1061, 1063, 1123, 1217, 1259, 1291, 1433, 1459, 1583, 1597, 1607, 1693, 1697, 1709, 1741, 1753, 1777, 1787, 1801, 1873, 1913, 1931, 1993, 2003, 2011, 2111, 2113, 2137, 2161, 2213, 2267, 2281, 2297, 2309, 2351, 2459, 2467, 2539, 2617, 2657, 2731, 2789, 2791, 2801, 2803, 2843, 2857, 2861, 2887, 2897, 2909, 2917, 2963, 3011, 3023, 3041, 3079, 3119, 3181, 3229, 3299, 3301, 3313, 3359, 3391, 3433, 3461, 3467, 3469, 3517, 3529, 3539, 3571, 3613.
-- H1 (OPEN): the parent conditions with the survivor list shrunk to R, and some prime q in [401, 2267] (necessarily
--   in R) divides a.
-- H2 (OPEN): the same, no prime in [401, 2267] divides a, and some prime in [2268, 3613] (necessarily in R)
--   divides a.
-- Both keep all parent conditions. No known unitary perfect number satisfies them.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 main

-- H1: the parent family with the shorter list R, and a prime of R up to 2267 divides a.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (3 ∣ padicValNat 2 n ∨ 5 ∣ padicValNat 2 n ∨ 7 ∣ padicValNat 2 n) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d, 2 ≤ d → d ≤ 400 → d % 2 = 1 → d ∉ ({3, 5, 7, 269, 353, 383} : Finset ℕ) → ¬ d ∣ padicValNat 2 n) →
    (∀ q, q.Prime → 401 ≤ q → q ≤ 3613 → q ∉ ([401, 409, 457, 487, 503, 593, 613, 619, 701, 739, 827, 857, 1031, 1061, 1063, 1123, 1217, 1259, 1291, 1433, 1459, 1583, 1597, 1607, 1693, 1697, 1709, 1741, 1753, 1777, 1787, 1801, 1873, 1913, 1931, 1993, 2003, 2011, 2111, 2113, 2137, 2161, 2213, 2267, 2281, 2297, 2309, 2351, 2459, 2467, 2539, 2617, 2657, 2731, 2789, 2791, 2801, 2803, 2843, 2857, 2861, 2887, 2897, 2909, 2917, 2963, 3011, 3023, 3041, 3079, 3119, 3181, 3229, 3299, 3301, 3313, 3359, 3391, 3433, 3461, 3467, 3469, 3517, 3529, 3539, 3571, 3613] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∃ q, q.Prime ∧ 401 ≤ q ∧ q ≤ 2267 ∧ q ∣ padicValNat 2 n) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 8) →
    padicValNat 2 n ≤ A

-- H2: the parent family with the shorter list R, and only primes of R above 2267 may divide a.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 13 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (3 ∣ padicValNat 2 n ∨ 5 ∣ padicValNat 2 n ∨ 7 ∣ padicValNat 2 n) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 3, 5, 7, 8, 269, 353, 383} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d, 2 ≤ d → d ≤ 400 → d % 2 = 1 → d ∉ ({3, 5, 7, 269, 353, 383} : Finset ℕ) → ¬ d ∣ padicValNat 2 n) →
    (∀ q, q.Prime → 401 ≤ q → q ≤ 3613 → q ∉ ([401, 409, 457, 487, 503, 593, 613, 619, 701, 739, 827, 857, 1031, 1061, 1063, 1123, 1217, 1259, 1291, 1433, 1459, 1583, 1597, 1607, 1693, 1697, 1709, 1741, 1753, 1777, 1787, 1801, 1873, 1913, 1931, 1993, 2003, 2011, 2111, 2113, 2137, 2161, 2213, 2267, 2281, 2297, 2309, 2351, 2459, 2467, 2539, 2617, 2657, 2731, 2789, 2791, 2801, 2803, 2843, 2857, 2861, 2887, 2897, 2909, 2917, 2963, 3011, 3023, 3041, 3079, 3119, 3181, 3229, 3299, 3301, 3313, 3359, 3391, 3433, 3461, 3467, 3469, 3517, 3529, 3539, 3571, 3613] : List ℕ) → ¬ q ∣ padicValNat 2 n) →
    (∀ q, q.Prime → 401 ≤ q → q ≤ 2267 → ¬ q ∣ padicValNat 2 n) →
    (∃ q, q.Prime ∧ 2267 < q ∧ q ≤ 3613 ∧ q ∣ padicValNat 2 n) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 8) →
    padicValNat 2 n ≤ A

theorem gd {a b : ℕ} (h : b % a = 0) : a ∣ b := Nat.dvd_of_mod_eq_zero h

theorem gb_lucas_cert (p a : ℕ) (fs : List (ℕ × ℕ))
    (hprod : p - 1 = (fs.map fun x => x.1 ^ x.2).prod)
    (hprime : ∀ x ∈ fs, x.1.Prime)
    (hpow : (a : ZMod p) ^ (p - 1) = 1)
    (hne : ∀ x ∈ fs, (a : ZMod p) ^ ((p - 1) / x.1) ≠ 1) : p.Prime := by
  refine lucas_primality p (a : ZMod p) hpow ?_
  intro q hq hd
  rw [hprod] at hd
  obtain ⟨y, hy, hqy⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  have hqx : q = x.1 := (Nat.prime_dvd_prime_iff_eq hq (hprime x hx)).mp (hq.dvd_of_dvd_pow hqy)
  subst hqx
  exact hne x hx


set_option maxRecDepth 100000 in
theorem gbp_37452571239931 : Nat.Prime 37452571239931 :=
  gb_lucas_cert 37452571239931 3 [(2, 1), (3, 1), (5, 1), (7, 2), (11, 1), (211, 1), (431, 1), (25469, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_6870297251 : Nat.Prime 6870297251 :=
  gb_lucas_cert 6870297251 2 [(2, 1), (5, 3), (53, 1), (67, 1), (71, 1), (109, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_42994320196759 : Nat.Prime 42994320196759 :=
  gb_lucas_cert 42994320196759 6 [(2, 1), (3, 1), (7, 1), (149, 1), (6870297251, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_6870297251 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_76834966209858049526107 : Nat.Prime 76834966209858049526107 :=
  gb_lucas_cert 76834966209858049526107 3 [(2, 1), (3, 1), (463, 1), (643303, 1), (42994320196759, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_42994320196759 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_40732698563 : Nat.Prime 40732698563 :=
  gb_lucas_cert 40732698563 2 [(2, 1), (23, 1), (661, 1), (1339627, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_15395951896033322050978817 : Nat.Prime 15395951896033322050978817 :=
  gb_lucas_cert 15395951896033322050978817 3 [(2, 10), (11, 1), (389, 1), (491, 1), (175687, 1), (40732698563, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_40732698563 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_443418473521 : Nat.Prime 443418473521 :=
  gb_lucas_cert 443418473521 29 [(2, 4), (3, 2), (5, 1), (11, 1), (41, 1), (521, 1), (2621, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_300012499 : Nat.Prime 300012499 :=
  gb_lucas_cert 300012499 3 [(2, 1), (3, 4), (17, 1), (41, 1), (2657, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1533926272849 : Nat.Prime 1533926272849 :=
  gb_lucas_cert 1533926272849 7 [(2, 4), (3, 1), (547, 1), (58421933, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1412480933 : Nat.Prime 1412480933 :=
  gb_lucas_cert 1412480933 2 [(2, 2), (593, 1), (595481, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_522114085011580241 : Nat.Prime 522114085011580241 :=
  gb_lucas_cert 522114085011580241 7 [(2, 4), (5, 1), (29, 1), (283, 1), (563, 1), (1412480933, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_1412480933 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_73205584889 : Nat.Prime 73205584889 :=
  gb_lucas_cert 73205584889 3 [(2, 3), (571, 1), (16025741, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2655094158137 : Nat.Prime 2655094158137 :=
  gb_lucas_cert 2655094158137 3 [(2, 3), (7, 2), (25121, 1), (269623, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_21240753265097 : Nat.Prime 21240753265097 :=
  gb_lucas_cert 21240753265097 3 [(2, 3), (2655094158137, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> first | exact gbp_2655094158137 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_9293424294571360217 : Nat.Prime 9293424294571360217 :=
  gb_lucas_cert 9293424294571360217 3 [(2, 3), (7, 1), (13, 1), (601, 1), (21240753265097, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_21240753265097 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1081756861144651 : Nat.Prime 1081756861144651 :=
  gb_lucas_cert 1081756861144651 14 [(2, 1), (3, 2), (5, 2), (53, 1), (643, 1), (5507, 1), (12809, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4668478921 : Nat.Prime 4668478921 :=
  gb_lucas_cert 4668478921 47 [(2, 3), (3, 2), (5, 1), (7, 2), (383, 1), (691, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5045586197318561 : Nat.Prime 5045586197318561 :=
  gb_lucas_cert 5045586197318561 3 [(2, 5), (5, 1), (709, 1), (907, 1), (5683, 1), (8629, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_396485324677401403 : Nat.Prime 396485324677401403 :=
  gb_lucas_cert 396485324677401403 5 [(2, 1), (3, 1), (83, 1), (733, 1), (2141, 1), (7043, 1), (72031, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_20659087567 : Nat.Prime 20659087567 :=
  gb_lucas_cert 20659087567 3 [(2, 1), (3, 2), (13, 1), (37, 1), (2386127, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_417817067 : Nat.Prime 417817067 :=
  gb_lucas_cert 417817067 5 [(2, 1), (757, 1), (275969, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1485778288798957523 : Nat.Prime 1485778288798957523 :=
  gb_lucas_cert 1485778288798957523 5 [(2, 1), (761, 1), (55051, 1), (92831, 1), (191021, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_7102927740195899 : Nat.Prime 7102927740195899 :=
  gb_lucas_cert 7102927740195899 6 [(2, 1), (13, 1), (41, 1), (811, 1), (20431, 1), (402133, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_131147801 : Nat.Prime 131147801 :=
  gb_lucas_cert 131147801 3 [(2, 3), (5, 2), (7, 1), (113, 1), (829, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_3475782313453 : Nat.Prime 3475782313453 :=
  gb_lucas_cert 3475782313453 2 [(2, 2), (3, 3), (63737, 1), (504937, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_290909945452340651251 : Nat.Prime 290909945452340651251 :=
  gb_lucas_cert 290909945452340651251 3 [(2, 1), (3, 1), (5, 4), (11, 1), (2029, 1), (3475782313453, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_3475782313453 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1377062372371126895706481139 : Nat.Prime 1377062372371126895706481139 :=
  gb_lucas_cert 1377062372371126895706481139 6 [(2, 1), (7, 1), (13, 1), (31, 1), (839, 1), (290909945452340651251, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_290909945452340651251 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_535070645969 : Nat.Prime 535070645969 :=
  gb_lucas_cert 535070645969 3 [(2, 4), (101, 1), (593, 1), (647, 1), (863, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_8156908781432775187914049 : Nat.Prime 8156908781432775187914049 :=
  gb_lucas_cert 8156908781432775187914049 23 [(2, 6), (3, 1), (7, 1), (907, 1), (1279, 1), (1553, 1), (53149, 1), (63384337, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_425796183929 : Nat.Prime 425796183929 :=
  gb_lucas_cert 425796183929 3 [(2, 3), (29, 1), (953, 1), (1229, 1), (1567, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_880060241 : Nat.Prime 880060241 :=
  gb_lucas_cert 880060241 3 [(2, 4), (5, 1), (19, 2), (31, 1), (983, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_444087381511 : Nat.Prime 444087381511 :=
  gb_lucas_cert 444087381511 7 [(2, 1), (3, 2), (5, 1), (13807, 1), (357377, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_36223496281867089379 : Nat.Prime 36223496281867089379 :=
  gb_lucas_cert 36223496281867089379 2 [(2, 1), (3, 1), (263, 1), (51691, 1), (444087381511, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_444087381511 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_31309721343425737972332358633 : Nat.Prime 31309721343425737972332358633 :=
  gb_lucas_cert 31309721343425737972332358633 19 [(2, 3), (3, 4), (7, 1), (11, 1), (17, 1), (1019, 1), (36223496281867089379, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_36223496281867089379 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_24651922299337 : Nat.Prime 24651922299337 :=
  gb_lucas_cert 24651922299337 15 [(2, 3), (3, 2), (29, 1), (1033, 1), (11429309, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_26015176530521 : Nat.Prime 26015176530521 :=
  gb_lucas_cert 26015176530521 3 [(2, 3), (5, 1), (31, 2), (73, 1), (1051, 1), (8821, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_7681945177 : Nat.Prime 7681945177 :=
  gb_lucas_cert 7681945177 15 [(2, 3), (3, 3), (17, 1), (19, 1), (103, 1), (1069, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_121398914459 : Nat.Prime 121398914459 :=
  gb_lucas_cert 121398914459 6 [(2, 1), (107, 1), (1087, 1), (521881, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_79758014977129241 : Nat.Prime 79758014977129241 :=
  gb_lucas_cert 79758014977129241 15 [(2, 3), (5, 1), (101, 1), (9887, 1), (21247, 1), (93979, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4176767728322304092689 : Nat.Prime 4176767728322304092689 :=
  gb_lucas_cert 4176767728322304092689 7 [(2, 4), (3, 1), (1091, 1), (79758014977129241, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_79758014977129241 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_101399777 : Nat.Prime 101399777 :=
  gb_lucas_cert 101399777 3 [(2, 5), (29, 1), (109267, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4498094107721 : Nat.Prime 4498094107721 :=
  gb_lucas_cert 4498094107721 3 [(2, 3), (5, 1), (1109, 1), (101399777, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_101399777 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_70533063399945787 : Nat.Prime 70533063399945787 :=
  gb_lucas_cert 70533063399945787 3 [(2, 1), (3, 1), (397, 1), (1117, 1), (8353, 1), (3173623, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5297035427 : Nat.Prime 5297035427 :=
  gb_lucas_cert 5297035427 5 [(2, 1), (29, 1), (41, 1), (1129, 1), (1973, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1121613946001 : Nat.Prime 1121613946001 :=
  gb_lucas_cert 1121613946001 3 [(2, 4), (5, 3), (479, 1), (1170787, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_626523937064728884681163 : Nat.Prime 626523937064728884681163 :=
  gb_lucas_cert 626523937064728884681163 3 [(2, 1), (3, 1), (13, 1), (443, 1), (1187, 1), (13619, 1), (1121613946001, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_1121613946001 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_3777892251034479160417 : Nat.Prime 3777892251034479160417 :=
  gb_lucas_cert 3777892251034479160417 5 [(2, 5), (3, 1), (41, 1), (193, 1), (1213, 1), (1014889, 1), (4039781, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5680156935617 : Nat.Prime 5680156935617 :=
  gb_lucas_cert 5680156935617 3 [(2, 6), (79, 1), (1231, 1), (912631, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_155752053019 : Nat.Prime 155752053019 :=
  gb_lucas_cert 155752053019 3 [(2, 1), (3, 1), (577, 1), (1297, 1), (34687, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_7000865569 : Nat.Prime 7000865569 :=
  gb_lucas_cert 7000865569 7 [(2, 5), (3, 2), (61, 1), (223, 1), (1787, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_18216252210539 : Nat.Prime 18216252210539 :=
  gb_lucas_cert 18216252210539 6 [(2, 1), (1301, 1), (7000865569, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_7000865569 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_303604203509 : Nat.Prime 303604203509 :=
  gb_lucas_cert 303604203509 2 [(2, 2), (18289, 1), (4150093, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_53204563686868873577 : Nat.Prime 53204563686868873577 :=
  gb_lucas_cert 53204563686868873577 3 [(2, 3), (11, 1), (47, 1), (1303, 1), (2445139, 1), (4037573, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_102725010187 : Nat.Prime 102725010187 :=
  gb_lucas_cert 102725010187 3 [(2, 1), (3, 1), (17, 1), (31, 1), (1321, 1), (24593, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_99911168729 : Nat.Prime 99911168729 :=
  gb_lucas_cert 99911168729 3 [(2, 3), (7, 1), (211, 1), (8455583, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_542204060920476295985452379 : Nat.Prime 542204060920476295985452379 :=
  gb_lucas_cert 542204060920476295985452379 6 [(2, 1), (1373, 1), (20219, 1), (97743643, 1), (99911168729, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_99911168729 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_19953254651513 : Nat.Prime 19953254651513 :=
  gb_lucas_cert 19953254651513 5 [(2, 3), (7, 1), (13, 1), (19, 1), (163, 1), (337, 1), (26261, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_113738319658736238418567892099 : Nat.Prime 113738319658736238418567892099 :=
  gb_lucas_cert 113738319658736238418567892099 6 [(2, 1), (31, 1), (1381, 1), (2707, 1), (24593449, 1), (19953254651513, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_19953254651513 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_16986794977 : Nat.Prime 16986794977 :=
  gb_lucas_cert 16986794977 5 [(2, 5), (3, 2), (181, 1), (229, 1), (1423, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1963384481 : Nat.Prime 1963384481 :=
  gb_lucas_cert 1963384481 3 [(2, 5), (5, 1), (733, 1), (16741, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1548733385688649 : Nat.Prime 1548733385688649 :=
  gb_lucas_cert 1548733385688649 17 [(2, 3), (3, 1), (23, 1), (1429, 1), (1963384481, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_1963384481 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_233843479 : Nat.Prime 233843479 :=
  gb_lucas_cert 233843479 6 [(2, 1), (3, 1), (11, 1), (31, 1), (37, 1), (3089, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_65010825596791 : Nat.Prime 65010825596791 :=
  gb_lucas_cert 65010825596791 7 [(2, 1), (3, 2), (5, 1), (3089, 1), (233843479, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_233843479 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1238047460871066723939449 : Nat.Prime 1238047460871066723939449 :=
  gb_lucas_cert 1238047460871066723939449 3 [(2, 3), (277, 1), (1447, 1), (5939, 1), (65010825596791, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_65010825596791 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_118241447 : Nat.Prime 118241447 :=
  gb_lucas_cert 118241447 5 [(2, 1), (19, 1), (211, 1), (14747, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_87238974742151728369 : Nat.Prime 87238974742151728369 :=
  gb_lucas_cert 87238974742151728369 7 [(2, 4), (3, 1), (73, 1), (1471, 1), (143141, 1), (118241447, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_118241447 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2766409845253 : Nat.Prime 2766409845253 :=
  gb_lucas_cert 2766409845253 5 [(2, 2), (3, 1), (23, 1), (2971, 1), (3373687, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_98860422229961209 : Nat.Prime 98860422229961209 :=
  gb_lucas_cert 98860422229961209 19 [(2, 3), (3, 1), (1489, 1), (2766409845253, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_2766409845253 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_12344417513 : Nat.Prime 12344417513 :=
  gb_lucas_cert 12344417513 5 [(2, 3), (7, 2), (1489, 1), (21149, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1592062201 : Nat.Prime 1592062201 :=
  gb_lucas_cert 1592062201 13 [(2, 3), (3, 2), (5, 2), (571, 1), (1549, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_19846184569 : Nat.Prime 19846184569 :=
  gb_lucas_cert 19846184569 11 [(2, 3), (3, 1), (7, 1), (29, 1), (43, 1), (61, 1), (1553, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4934253470059 : Nat.Prime 4934253470059 :=
  gb_lucas_cert 4934253470059 7 [(2, 1), (3, 2), (11, 2), (1619, 1), (1399319, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1409134715929 : Nat.Prime 1409134715929 :=
  gb_lucas_cert 1409134715929 7 [(2, 3), (3, 7), (1619, 1), (49747, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_49666564149465937 : Nat.Prime 49666564149465937 :=
  gb_lucas_cert 49666564149465937 5 [(2, 4), (3, 1), (17, 1), (61, 1), (83, 1), (1637, 1), (7343741, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_10645257313 : Nat.Prime 10645257313 :=
  gb_lucas_cert 10645257313 7 [(2, 5), (3, 2), (1657, 1), (22307, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5322628657 : Nat.Prime 5322628657 :=
  gb_lucas_cert 5322628657 5 [(2, 4), (3, 2), (1657, 1), (22307, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2581722618387947 : Nat.Prime 2581722618387947 :=
  gb_lucas_cert 2581722618387947 5 [(2, 1), (11, 1), (37, 1), (1277, 1), (1663, 1), (1493489, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_12209847761303531 : Nat.Prime 12209847761303531 :=
  gb_lucas_cert 12209847761303531 6 [(2, 1), (5, 1), (13, 2), (151, 1), (1723, 1), (27769069, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1016572313 : Nat.Prime 1016572313 :=
  gb_lucas_cert 1016572313 3 [(2, 3), (7, 1), (1747, 1), (10391, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_26617305107 : Nat.Prime 26617305107 :=
  gb_lucas_cert 26617305107 5 [(2, 1), (7, 1), (1783, 1), (1066313, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_369684793 : Nat.Prime 369684793 :=
  gb_lucas_cert 369684793 15 [(2, 3), (3, 2), (5134511, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2218108759 : Nat.Prime 2218108759 :=
  gb_lucas_cert 2218108759 6 [(2, 1), (3, 1), (369684793, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_369684793 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_84262124054057 : Nat.Prime 84262124054057 :=
  gb_lucas_cert 84262124054057 3 [(2, 3), (13, 2), (19, 1), (41, 1), (80005207, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_44752800766129247787974857 : Nat.Prime 44752800766129247787974857 :=
  gb_lucas_cert 44752800766129247787974857 5 [(2, 3), (3, 2), (853, 1), (1831, 1), (4723, 1), (84262124054057, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_84262124054057 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_793755076759499 : Nat.Prime 793755076759499 :=
  gb_lucas_cert 793755076759499 10 [(2, 1), (7, 1), (19, 1), (1847, 1), (2341, 1), (690139, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4125314404643 : Nat.Prime 4125314404643 :=
  gb_lucas_cert 4125314404643 2 [(2, 1), (23, 1), (43, 1), (21713, 1), (96053, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_46063260642243739 : Nat.Prime 46063260642243739 :=
  gb_lucas_cert 46063260642243739 3 [(2, 1), (3, 1), (1861, 1), (4125314404643, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_4125314404643 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_78779287436921 : Nat.Prime 78779287436921 :=
  gb_lucas_cert 78779287436921 3 [(2, 3), (5, 1), (7, 1), (101, 1), (137, 1), (1867, 1), (10891, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_453020089 : Nat.Prime 453020089 :=
  gb_lucas_cert 453020089 26 [(2, 3), (3, 1), (3491, 1), (5407, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_239827826219 : Nat.Prime 239827826219 :=
  gb_lucas_cert 239827826219 6 [(2, 1), (29, 1), (1327, 1), (1669, 1), (1867, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_329790326521 : Nat.Prime 329790326521 :=
  gb_lucas_cert 329790326521 7 [(2, 3), (3, 1), (5, 1), (1877, 1), (1464173, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_164895163261 : Nat.Prime 164895163261 :=
  gb_lucas_cert 164895163261 6 [(2, 2), (3, 1), (5, 1), (1877, 1), (1464173, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1522229335747 : Nat.Prime 1522229335747 :=
  gb_lucas_cert 1522229335747 3 [(2, 1), (3, 1), (7, 1), (1699, 1), (1879, 1), (11353, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1171910075673564673 : Nat.Prime 1171910075673564673 :=
  gb_lucas_cert 1171910075673564673 5 [(2, 9), (3, 1), (1901, 1), (6343, 1), (63274139, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_977101033 : Nat.Prime 977101033 :=
  gb_lucas_cert 977101033 5 [(2, 3), (3, 1), (37, 1), (577, 1), (1907, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_40248121401154887811 : Nat.Prime 40248121401154887811 :=
  gb_lucas_cert 40248121401154887811 3 [(2, 1), (3, 1), (5, 1), (19, 1), (1951, 1), (2567557, 1), (14095919, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1390288661 : Nat.Prime 1390288661 :=
  gb_lucas_cert 1390288661 2 [(2, 2), (5, 1), (69514433, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_232930081 : Nat.Prime 232930081 :=
  gb_lucas_cert 232930081 7 [(2, 5), (3, 6), (5, 1), (1997, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_8332469771 : Nat.Prime 8332469771 :=
  gb_lucas_cert 8332469771 2 [(2, 1), (5, 1), (41, 1), (839, 1), (24223, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_149239540543549140033403 : Nat.Prime 149239540543549140033403 :=
  gb_lucas_cert 149239540543549140033403 3 [(2, 1), (3, 1), (1999, 1), (6151, 1), (242773, 1), (8332469771, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_8332469771 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_9541130609089 : Nat.Prime 9541130609089 :=
  gb_lucas_cert 9541130609089 19 [(2, 6), (3, 3), (13, 1), (67, 1), (2039, 1), (3109, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_7512701267 : Nat.Prime 7512701267 :=
  gb_lucas_cert 7512701267 2 [(2, 1), (7, 2), (113, 1), (678409, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_13466353763 : Nat.Prime 13466353763 :=
  gb_lucas_cert 13466353763 5 [(2, 1), (2053, 1), (3279677, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_530304394013 : Nat.Prime 530304394013 :=
  gb_lucas_cert 530304394013 2 [(2, 2), (59, 1), (71, 1), (5569, 1), (5683, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_122530012063067729 : Nat.Prime 122530012063067729 :=
  gb_lucas_cert 122530012063067729 3 [(2, 4), (7, 1), (2063, 1), (530304394013, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_530304394013 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_104616593 : Nat.Prime 104616593 :=
  gb_lucas_cert 104616593 3 [(2, 4), (43, 1), (73, 1), (2083, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_461407800629579 : Nat.Prime 461407800629579 :=
  gb_lucas_cert 461407800629579 2 [(2, 1), (11, 1), (71, 1), (31019, 1), (9523051, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2143284658318092077409348811 : Nat.Prime 2143284658318092077409348811 :=
  gb_lucas_cert 2143284658318092077409348811 3 [(2, 1), (3, 2), (5, 1), (2087, 1), (24730333, 1), (461407800629579, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_461407800629579 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_18717206486633 : Nat.Prime 18717206486633 :=
  gb_lucas_cert 18717206486633 3 [(2, 3), (2131, 1), (15277, 1), (71867, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_115734859 : Nat.Prime 115734859 :=
  gb_lucas_cert 115734859 11 [(2, 1), (3, 1), (2143, 1), (9001, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_243535603793 : Nat.Prime 243535603793 :=
  gb_lucas_cert 243535603793 3 [(2, 4), (13, 1), (2179, 1), (537331, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5798466757 : Nat.Prime 5798466757 :=
  gb_lucas_cert 5798466757 2 [(2, 2), (3, 3), (1123, 1), (47809, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2986866089847401 : Nat.Prime 2986866089847401 :=
  gb_lucas_cert 2986866089847401 3 [(2, 3), (5, 2), (1277, 1), (1571, 1), (2207, 1), (3373, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_140623057 : Nat.Prime 140623057 :=
  gb_lucas_cert 140623057 15 [(2, 4), (3, 2), (7, 1), (61, 1), (2287, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_6283851770177 : Nat.Prime 6283851770177 :=
  gb_lucas_cert 6283851770177 3 [(2, 6), (83, 1), (157, 1), (661, 1), (11399, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2294473067658889427 : Nat.Prime 2294473067658889427 :=
  gb_lucas_cert 2294473067658889427 5 [(2, 1), (79, 1), (2311, 1), (6283851770177, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_6283851770177 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_257214817 : Nat.Prime 257214817 :=
  gb_lucas_cert 257214817 5 [(2, 5), (3, 2), (893107, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_46853377733 : Nat.Prime 46853377733 :=
  gb_lucas_cert 46853377733 2 [(2, 2), (7, 1), (131, 1), (12773549, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1425935697926123 : Nat.Prime 1425935697926123 :=
  gb_lucas_cert 1425935697926123 2 [(2, 1), (15217, 1), (46853377733, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_46853377733 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_60538279723351490656499 : Nat.Prime 60538279723351490656499 :=
  gb_lucas_cert 60538279723351490656499 6 [(2, 1), (7, 1), (1279, 1), (2371, 1), (1425935697926123, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_1425935697926123 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1222886099 : Nat.Prime 1222886099 :=
  gb_lucas_cert 1222886099 6 [(2, 1), (7, 1), (2389, 1), (36563, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_74878248587 : Nat.Prime 74878248587 :=
  gb_lucas_cert 74878248587 5 [(2, 1), (17, 1), (41, 1), (2411, 1), (22279, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_326117333 : Nat.Prime 326117333 :=
  gb_lucas_cert 326117333 2 [(2, 2), (43, 1), (1896031, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_11043040569992611 : Nat.Prime 11043040569992611 :=
  gb_lucas_cert 11043040569992611 19 [(2, 1), (3, 1), (5, 1), (467, 1), (2417, 1), (326117333, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_326117333 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_12615962353 : Nat.Prime 12615962353 :=
  gb_lucas_cert 12615962353 5 [(2, 4), (3, 1), (7, 1), (1753, 1), (21419, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_18035401300978211 : Nat.Prime 18035401300978211 :=
  gb_lucas_cert 18035401300978211 6 [(2, 1), (5, 1), (59, 1), (2423, 1), (12615962353, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_12615962353 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_166994456490539 : Nat.Prime 166994456490539 :=
  gb_lucas_cert 166994456490539 2 [(2, 1), (97, 1), (307, 1), (1039, 1), (2698649, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_772709291 : Nat.Prime 772709291 :=
  gb_lucas_cert 772709291 2 [(2, 1), (5, 1), (19, 1), (4066891, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_90388442024017 : Nat.Prime 90388442024017 :=
  gb_lucas_cert 90388442024017 13 [(2, 4), (3, 1), (2437, 1), (772709291, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_772709291 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_277470601 : Nat.Prime 277470601 :=
  gb_lucas_cert 277470601 31 [(2, 3), (3, 1), (5, 2), (11, 1), (17, 1), (2473, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_138735301 : Nat.Prime 138735301 :=
  gb_lucas_cert 138735301 6 [(2, 2), (3, 1), (5, 2), (11, 1), (17, 1), (2473, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_160680216811 : Nat.Prime 160680216811 :=
  gb_lucas_cert 160680216811 3 [(2, 1), (3, 1), (5, 1), (16223, 1), (330149, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2430448959483187 : Nat.Prime 2430448959483187 :=
  gb_lucas_cert 2430448959483187 3 [(2, 1), (3, 1), (2521, 1), (160680216811, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_160680216811 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5573809993 : Nat.Prime 5573809993 :=
  gb_lucas_cert 5573809993 5 [(2, 3), (3, 1), (17, 1), (2521, 1), (5419, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_491560697 : Nat.Prime 491560697 :=
  gb_lucas_cert 491560697 3 [(2, 3), (11, 1), (2207, 1), (2531, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_357089617 : Nat.Prime 357089617 :=
  gb_lucas_cert 357089617 5 [(2, 4), (3, 2), (13, 1), (190753, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2200518343112291 : Nat.Prime 2200518343112291 :=
  gb_lucas_cert 2200518343112291 6 [(2, 1), (5, 1), (241, 1), (2557, 1), (357089617, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_357089617 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_155612167241 : Nat.Prime 155612167241 :=
  gb_lucas_cert 155612167241 3 [(2, 3), (5, 1), (59, 1), (107, 1), (241, 1), (2557, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_20946695947 : Nat.Prime 20946695947 :=
  gb_lucas_cert 20946695947 3 [(2, 1), (3, 1), (11, 1), (347, 1), (353, 1), (2591, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_43604081609419 : Nat.Prime 43604081609419 :=
  gb_lucas_cert 43604081609419 7 [(2, 1), (3, 4), (11, 1), (2423, 1), (2621, 1), (3853, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_215884937 : Nat.Prime 215884937 :=
  gb_lucas_cert 215884937 3 [(2, 3), (37, 1), (277, 1), (2633, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_56912491481 : Nat.Prime 56912491481 :=
  gb_lucas_cert 56912491481 7 [(2, 3), (5, 1), (13, 1), (2659, 1), (41161, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_135065727810019 : Nat.Prime 135065727810019 :=
  gb_lucas_cert 135065727810019 3 [(2, 1), (3, 3), (17, 1), (2663, 1), (55249877, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_10477724303 : Nat.Prime 10477724303 :=
  gb_lucas_cert 10477724303 5 [(2, 1), (29, 1), (3137, 1), (57587, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_55972003226627 : Nat.Prime 55972003226627 :=
  gb_lucas_cert 55972003226627 5 [(2, 1), (2671, 1), (10477724303, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact gbp_10477724303 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_98771333443337 : Nat.Prime 98771333443337 :=
  gb_lucas_cert 98771333443337 3 [(2, 3), (569, 1), (2677, 1), (8105509, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_16461888907223 : Nat.Prime 16461888907223 :=
  gb_lucas_cert 16461888907223 5 [(2, 1), (11, 1), (23, 1), (41, 1), (269, 1), (2949803, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_730365133 : Nat.Prime 730365133 :=
  gb_lucas_cert 730365133 2 [(2, 2), (3, 1), (7, 1), (8694823, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_435024462708259 : Nat.Prime 435024462708259 :=
  gb_lucas_cert 435024462708259 3 [(2, 1), (3, 1), (37, 1), (2683, 1), (730365133, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_730365133 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_250398288859 : Nat.Prime 250398288859 :=
  gb_lucas_cert 250398288859 10 [(2, 1), (3, 1), (41, 1), (73, 1), (2683, 1), (5197, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_94100896747655018219 : Nat.Prime 94100896747655018219 :=
  gb_lucas_cert 94100896747655018219 2 [(2, 1), (61, 1), (4673, 1), (15361, 1), (22727, 1), (472799, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_24273514517851107259627489 : Nat.Prime 24273514517851107259627489 :=
  gb_lucas_cert 24273514517851107259627489 11 [(2, 5), (3, 1), (2687, 1), (94100896747655018219, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_94100896747655018219 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_24613155461651 : Nat.Prime 24613155461651 :=
  gb_lucas_cert 24613155461651 7 [(2, 1), (5, 2), (7, 1), (2713, 1), (25920863, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_180721913 : Nat.Prime 180721913 :=
  gb_lucas_cert 180721913 3 [(2, 3), (7, 1), (37, 1), (87221, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_356573483576567539 : Nat.Prime 356573483576567539 :=
  gb_lucas_cert 356573483576567539 3 [(2, 1), (3, 1), (41, 1), (2729, 1), (2939, 1), (180721913, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_180721913 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_6487732891332257 : Nat.Prime 6487732891332257 :=
  gb_lucas_cert 6487732891332257 3 [(2, 5), (163, 1), (173, 1), (457, 1), (503, 1), (31277, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_3566955543654474898601 : Nat.Prime 3566955543654474898601 :=
  gb_lucas_cert 3566955543654474898601 7 [(2, 3), (5, 2), (2749, 1), (6487732891332257, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_6487732891332257 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_20558026297 : Nat.Prime 20558026297 :=
  gb_lucas_cert 20558026297 5 [(2, 3), (3, 2), (19, 1), (373, 1), (40289, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_159394272162739049 : Nat.Prime 159394272162739049 :=
  gb_lucas_cert 159394272162739049 3 [(2, 3), (349, 1), (2777, 1), (20558026297, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_20558026297 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_8725424009 : Nat.Prime 8725424009 :=
  gb_lucas_cert 8725424009 3 [(2, 3), (7, 1), (89, 1), (1750687, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_19182338609193979 : Nat.Prime 19182338609193979 :=
  gb_lucas_cert 19182338609193979 3 [(2, 1), (3, 1), (131, 1), (2797, 1), (8725424009, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_8725424009 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_11455360153 : Nat.Prime 11455360153 :=
  gb_lucas_cert 11455360153 5 [(2, 3), (3, 1), (2833, 1), (168481, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_818240011 : Nat.Prime 818240011 :=
  gb_lucas_cert 818240011 3 [(2, 1), (3, 1), (5, 1), (7, 1), (3896381, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_130384153 : Nat.Prime 130384153 :=
  gb_lucas_cert 130384153 5 [(2, 3), (3, 2), (17, 1), (37, 1), (2879, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_2632632811 : Nat.Prime 2632632811 :=
  gb_lucas_cert 2632632811 7 [(2, 1), (3, 1), (5, 1), (2971, 1), (29537, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_658158203 : Nat.Prime 658158203 :=
  gb_lucas_cert 658158203 2 [(2, 1), (13, 1), (23, 1), (47, 1), (23417, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_4786259980684433 : Nat.Prime 4786259980684433 :=
  gb_lucas_cert 4786259980684433 3 [(2, 4), (29, 1), (37, 1), (43, 1), (167, 1), (38823229, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_9572519961368867 : Nat.Prime 9572519961368867 :=
  gb_lucas_cert 9572519961368867 2 [(2, 1), (4786259980684433, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> first | exact gbp_4786259980684433 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_10630249234531161631644616499 : Nat.Prime 10630249234531161631644616499 :=
  gb_lucas_cert 10630249234531161631644616499 6 [(2, 1), (13, 1), (2999, 1), (14241881, 1), (9572519961368867, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_9572519961368867 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_44999834993257 : Nat.Prime 44999834993257 :=
  gb_lucas_cert 44999834993257 5 [(2, 3), (3, 1), (11, 1), (13, 1), (1237, 1), (3019, 1), (3511, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_308234855107 : Nat.Prime 308234855107 :=
  gb_lucas_cert 308234855107 2 [(2, 1), (3, 2), (115301, 1), (148517, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_42246252507441315337 : Nat.Prime 42246252507441315337 :=
  gb_lucas_cert 42246252507441315337 5 [(2, 3), (3, 1), (1873, 1), (3049, 1), (308234855107, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_308234855107 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_25201499013751889 : Nat.Prime 25201499013751889 :=
  gb_lucas_cert 25201499013751889 3 [(2, 4), (331, 1), (1789, 1), (3083, 1), (862769, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_456194177 : Nat.Prime 456194177 :=
  gb_lucas_cert 456194177 3 [(2, 7), (3564017, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_127647692666371 : Nat.Prime 127647692666371 :=
  gb_lucas_cert 127647692666371 13 [(2, 1), (3, 2), (5, 1), (3109, 1), (456194177, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_456194177 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_191089360279 : Nat.Prime 191089360279 :=
  gb_lucas_cert 191089360279 3 [(2, 1), (3, 3), (4139, 1), (854963, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1800986897 : Nat.Prime 1800986897 :=
  gb_lucas_cert 1800986897 3 [(2, 4), (19, 1), (1873, 1), (3163, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_300164483 : Nat.Prime 300164483 :=
  gb_lucas_cert 300164483 2 [(2, 1), (5179, 1), (28979, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_140961011 : Nat.Prime 140961011 :=
  gb_lucas_cert 140961011 6 [(2, 1), (5, 1), (3187, 1), (4423, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_303636899 : Nat.Prime 303636899 :=
  gb_lucas_cert 303636899 6 [(2, 1), (17, 1), (41, 1), (67, 1), (3251, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5967000268841 : Nat.Prime 5967000268841 :=
  gb_lucas_cert 5967000268841 3 [(2, 3), (5, 1), (13, 1), (29, 1), (31, 1), (3257, 1), (3919, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_40998867809 : Nat.Prime 40998867809 :=
  gb_lucas_cert 40998867809 3 [(2, 5), (23291, 1), (55009, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_6413534889097489 : Nat.Prime 6413534889097489 :=
  gb_lucas_cert 6413534889097489 7 [(2, 4), (3, 1), (3259, 1), (40998867809, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_40998867809 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_3959143289 : Nat.Prime 3959143289 :=
  gb_lucas_cert 3959143289 3 [(2, 3), (3929, 1), (125959, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_16343351415278579 : Nat.Prime 16343351415278579 :=
  gb_lucas_cert 16343351415278579 6 [(2, 1), (631, 1), (3271, 1), (3959143289, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_3959143289 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_162423607 : Nat.Prime 162423607 :=
  gb_lucas_cert 162423607 5 [(2, 1), (3, 1), (29, 1), (251, 1), (3719, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_71361048224221793 : Nat.Prime 71361048224221793 :=
  gb_lucas_cert 71361048224221793 3 [(2, 5), (607, 1), (22619, 1), (162423607, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_162423607 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_1421083914337152785803 : Nat.Prime 1421083914337152785803 :=
  gb_lucas_cert 1421083914337152785803 3 [(2, 1), (3, 1), (3319, 1), (71361048224221793, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact gbp_71361048224221793 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_834307696081 : Nat.Prime 834307696081 :=
  gb_lucas_cert 834307696081 19 [(2, 4), (3, 3), (5, 1), (43, 1), (2687, 1), (3343, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_25639297067 : Nat.Prime 25639297067 :=
  gb_lucas_cert 25639297067 5 [(2, 1), (53, 1), (3463, 1), (69847, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_6349672641329 : Nat.Prime 6349672641329 :=
  gb_lucas_cert 6349672641329 3 [(2, 4), (19, 1), (23, 1), (53, 1), (59, 1), (83, 1), (3499, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_503269084739 : Nat.Prime 503269084739 :=
  gb_lucas_cert 503269084739 7 [(2, 1), (7, 1), (3499, 1), (10273733, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_45364660219 : Nat.Prime 45364660219 :=
  gb_lucas_cert 45364660219 2 [(2, 1), (3, 2), (139, 1), (18131359, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_10560076335099259 : Nat.Prime 10560076335099259 :=
  gb_lucas_cert 10560076335099259 10 [(2, 1), (3, 1), (11, 1), (3527, 1), (45364660219, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact gbp_45364660219 | norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_10115300083529 : Nat.Prime 10115300083529 :=
  gb_lucas_cert 10115300083529 3 [(2, 3), (37, 1), (3527, 1), (9689059, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_569572831523 : Nat.Prime 569572831523 :=
  gb_lucas_cert 569572831523 5 [(2, 1), (3541, 1), (80425421, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_47464402627 : Nat.Prime 47464402627 :=
  gb_lucas_cert 47464402627 3 [(2, 1), (3, 3), (19, 1), (46261601, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_5272503459827 : Nat.Prime 5272503459827 :=
  gb_lucas_cert 5272503459827 5 [(2, 1), (23, 1), (3557, 1), (32223683, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_468954881 : Nat.Prime 468954881 :=
  gb_lucas_cert 468954881 3 [(2, 8), (5, 1), (103, 1), (3557, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_913672095314742083 : Nat.Prime 913672095314742083 :=
  gb_lucas_cert 913672095314742083 5 [(2, 1), (11, 1), (3559, 1), (1058731, 1), (11021839, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_157400574230808205685033 : Nat.Prime 157400574230808205685033 :=
  gb_lucas_cert 157400574230808205685033 3 [(2, 3), (347, 1), (443, 1), (1039, 1), (3607, 1), (165931, 1), (205823, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_215862943 : Nat.Prime 215862943 :=
  gb_lucas_cert 215862943 3 [(2, 1), (3, 1), (35977157, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
theorem gbp_467640337 : Nat.Prime 467640337 :=
  gb_lucas_cert 467640337 5 [(2, 4), (3, 1), (37, 1), (73, 1), (3607, 1)] (by norm_num)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by norm_num; reduce_mod_char)
    (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> reduce_mod_char <;> decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_431 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (431) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (431) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g37452571239931 : 37452571239931 ∈ P := S2 37452571239931 gbp_37452571239931 (by norm_num) (hnz (by norm_num)) (R 37452571239931 (gd (by decide +kernel)))
  have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 37452571239931 g37452571239931 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_463 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (463) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (463) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g76834966209858049526107 : 76834966209858049526107 ∈ P := S2 76834966209858049526107 gbp_76834966209858049526107 (by norm_num) (hnz (by norm_num)) (R 76834966209858049526107 (gd (by decide +kernel)))
  have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 76834966209858049526107 g76834966209858049526107 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_491 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (491) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (491) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g15395951896033322050978817 : 15395951896033322050978817 ∈ P := S2 15395951896033322050978817 gbp_15395951896033322050978817 (by norm_num) (hnz (by norm_num)) (R 15395951896033322050978817 (gd (by decide +kernel)))
  have g6337 : 6337 ∈ P := S1 6337 (by norm_num) (by norm_num) (hnz (by norm_num)) 15395951896033322050978817 g15395951896033322050978817 (gd (by decide +kernel))
  have g3169 : 3169 ∈ P := S1 3169 (by norm_num) (by norm_num) (hnz (by norm_num)) 6337 g6337 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 3169 g3169 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_521 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (521) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (521) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g443418473521 : 443418473521 ∈ P := S2 443418473521 gbp_443418473521 (by norm_num) (hnz (by norm_num)) (R 443418473521 (gd (by decide +kernel)))
  have g300012499 : 300012499 ∈ P := S1 300012499 gbp_300012499 (by norm_num) (hnz (by norm_num)) 443418473521 g443418473521 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 300012499 g300012499 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_547 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (547) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (547) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1533926272849 : 1533926272849 ∈ P := S2 1533926272849 gbp_1533926272849 (by norm_num) (hnz (by norm_num)) (R 1533926272849 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1533926272849 g1533926272849 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_563 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (563) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (563) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g522114085011580241 : 522114085011580241 ∈ P := S2 522114085011580241 gbp_522114085011580241 (by norm_num) (hnz (by norm_num)) (R 522114085011580241 (gd (by decide +kernel)))
  have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 522114085011580241 g522114085011580241 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_571 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (571) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (571) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g73205584889 : 73205584889 ∈ P := S2 73205584889 gbp_73205584889 (by norm_num) (hnz (by norm_num)) (R 73205584889 (gd (by decide +kernel)))
  have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 73205584889 g73205584889 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 67 g67 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_601 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (601) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (601) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g9293424294571360217 : 9293424294571360217 ∈ P := S2 9293424294571360217 gbp_9293424294571360217 (by norm_num) (hnz (by norm_num)) (R 9293424294571360217 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 9293424294571360217 g9293424294571360217 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_643 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (643) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (643) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1081756861144651 : 1081756861144651 ∈ P := S2 1081756861144651 gbp_1081756861144651 (by norm_num) (hnz (by norm_num)) (R 1081756861144651 (gd (by decide +kernel)))
  have g87523 : 87523 ∈ P := S1 87523 (by norm_num) (by norm_num) (hnz (by norm_num)) 1081756861144651 g1081756861144651 (gd (by decide +kernel))
  have g21881 : 21881 ∈ P := S1 21881 (by norm_num) (by norm_num) (hnz (by norm_num)) 87523 g87523 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1081756861144651 g1081756861144651 21881 g21881 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_691 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (691) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (691) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4668478921 : 4668478921 ∈ P := S2 4668478921 gbp_4668478921 (by norm_num) (hnz (by norm_num)) (R 4668478921 (gd (by decide +kernel)))
  exact S6 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 4668478921 g4668478921 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_709 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (709) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (709) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5045586197318561 : 5045586197318561 ∈ P := S2 5045586197318561 gbp_5045586197318561 (by norm_num) (hnz (by norm_num)) (R 5045586197318561 (gd (by decide +kernel)))
  have g1637 : 1637 ∈ P := S1 1637 (by norm_num) (by norm_num) (hnz (by norm_num)) 5045586197318561 g5045586197318561 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 5045586197318561 g5045586197318561 1637 g1637 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_733 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (733) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (733) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g396485324677401403 : 396485324677401403 ∈ P := S2 396485324677401403 gbp_396485324677401403 (by norm_num) (hnz (by norm_num)) (R 396485324677401403 (gd (by decide +kernel)))
  have g20659087567 : 20659087567 ∈ P := S1 20659087567 gbp_20659087567 (by norm_num) (hnz (by norm_num)) 396485324677401403 g396485324677401403 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 20659087567 g20659087567 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_757 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (757) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (757) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g417817067 : 417817067 ∈ P := S2 417817067 gbp_417817067 (by norm_num) (hnz (by norm_num)) (R 417817067 (gd (by decide +kernel)))
  exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 417817067 g417817067 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_761 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (761) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (761) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1485778288798957523 : 1485778288798957523 ∈ P := S2 1485778288798957523 gbp_1485778288798957523 (by norm_num) (hnz (by norm_num)) (R 1485778288798957523 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1485778288798957523 g1485778288798957523 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_811 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (811) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (811) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7102927740195899 : 7102927740195899 ∈ P := S2 7102927740195899 gbp_7102927740195899 (by norm_num) (hnz (by norm_num)) (R 7102927740195899 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7102927740195899 g7102927740195899 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_829 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (829) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (829) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g131147801 : 131147801 ∈ P := S2 131147801 gbp_131147801 (by norm_num) (hnz (by norm_num)) (R 131147801 (gd (by decide +kernel)))
  have g1009 : 1009 ∈ P := S1 1009 (by norm_num) (by norm_num) (hnz (by norm_num)) 131147801 g131147801 (gd (by decide +kernel))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 131147801 g131147801 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 1009 g1009 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_839 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (839) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (839) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g1377062372371126895706481139 : 1377062372371126895706481139 ∈ P := S2 1377062372371126895706481139 gbp_1377062372371126895706481139 (by norm_num) (hnz (by norm_num)) (R 1377062372371126895706481139 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 1377062372371126895706481139 g1377062372371126895706481139 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_863 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (863) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (863) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g535070645969 : 535070645969 ∈ P := S2 535070645969 gbp_535070645969 (by norm_num) (hnz (by norm_num)) (R 535070645969 (gd (by decide +kernel)))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 535070645969 g535070645969 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 535070645969 g535070645969 29 g29 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_907 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (907) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (907) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g8156908781432775187914049 : 8156908781432775187914049 ∈ P := S2 8156908781432775187914049 gbp_8156908781432775187914049 (by norm_num) (hnz (by norm_num)) (R 8156908781432775187914049 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 8156908781432775187914049 g8156908781432775187914049 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_953 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (953) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (953) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g425796183929 : 425796183929 ∈ P := S2 425796183929 gbp_425796183929 (by norm_num) (hnz (by norm_num)) (R 425796183929 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 425796183929 g425796183929 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_983 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (983) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (983) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g880060241 : 880060241 ∈ P := S2 880060241 gbp_880060241 (by norm_num) (hnz (by norm_num)) (R 880060241 (gd (by decide +kernel)))
  have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 880060241 g880060241 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1019 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1019) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1019) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g31309721343425737972332358633 : 31309721343425737972332358633 ∈ P := S2 31309721343425737972332358633 gbp_31309721343425737972332358633 (by norm_num) (hnz (by norm_num)) (R 31309721343425737972332358633 (gd (by decide +kernel)))
  have g2311 : 2311 ∈ P := S1 2311 (by norm_num) (by norm_num) (hnz (by norm_num)) 31309721343425737972332358633 g31309721343425737972332358633 (gd (by decide +kernel))
  exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 2311 g2311 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1033 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1033) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1033) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g24651922299337 : 24651922299337 ∈ P := S2 24651922299337 gbp_24651922299337 (by norm_num) (hnz (by norm_num)) (R 24651922299337 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 24651922299337 g24651922299337 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1051 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1051) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1051) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g26015176530521 : 26015176530521 ∈ P := S2 26015176530521 gbp_26015176530521 (by norm_num) (hnz (by norm_num)) (R 26015176530521 (gd (by decide +kernel)))
  have g2131 : 2131 ∈ P := S1 2131 (by norm_num) (by norm_num) (hnz (by norm_num)) 26015176530521 g26015176530521 (gd (by decide +kernel))
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 2131 g2131 (gd (by decide +kernel))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 2131 g2131 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 41 g41 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1069 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1069) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1069) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g7681945177 : 7681945177 ∈ P := S2 7681945177 gbp_7681945177 (by norm_num) (hnz (by norm_num)) (R 7681945177 (gd (by decide +kernel)))
  have g7573 : 7573 ∈ P := S1 7573 (by norm_num) (by norm_num) (hnz (by norm_num)) 7681945177 g7681945177 (gd (by decide +kernel))
  have g541 : 541 ∈ P := S1 541 (by norm_num) (by norm_num) (hnz (by norm_num)) 7573 g7573 (gd (by decide +kernel))
  have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 541 g541 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 271 g271 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1087 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1087) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1087) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g121398914459 : 121398914459 ∈ P := S2 121398914459 gbp_121398914459 (by norm_num) (hnz (by norm_num)) (R 121398914459 (gd (by decide +kernel)))
  have g227 : 227 ∈ P := S1 227 (by norm_num) (by norm_num) (hnz (by norm_num)) 121398914459 g121398914459 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 227 g227 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1091 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1091) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1091) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4176767728322304092689 : 4176767728322304092689 ∈ P := S2 4176767728322304092689 gbp_4176767728322304092689 (by norm_num) (hnz (by norm_num)) (R 4176767728322304092689 (gd (by decide +kernel)))
  have g2617 : 2617 ∈ P := S1 2617 (by norm_num) (by norm_num) (hnz (by norm_num)) 4176767728322304092689 g4176767728322304092689 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 2617 g2617 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1109 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1109) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1109) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4498094107721 : 4498094107721 ∈ P := S2 4498094107721 gbp_4498094107721 (by norm_num) (hnz (by norm_num)) (R 4498094107721 (gd (by decide +kernel)))
  have g599 : 599 ∈ P := S1 599 (by norm_num) (by norm_num) (hnz (by norm_num)) 4498094107721 g4498094107721 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 599 g599 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1117 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1117) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1117) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g70533063399945787 : 70533063399945787 ∈ P := S2 70533063399945787 gbp_70533063399945787 (by norm_num) (hnz (by norm_num)) (R 70533063399945787 (gd (by decide +kernel)))
  have g10173539 : 10173539 ∈ P := S1 10173539 (by norm_num) (by norm_num) (hnz (by norm_num)) 70533063399945787 g70533063399945787 (gd (by decide +kernel))
  have g1619 : 1619 ∈ P := S1 1619 (by norm_num) (by norm_num) (hnz (by norm_num)) 70533063399945787 g70533063399945787 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1619 g1619 10173539 g10173539 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1129 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1129) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1129) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g5297035427 : 5297035427 ∈ P := S2 5297035427 gbp_5297035427 (by norm_num) (hnz (by norm_num)) (R 5297035427 (gd (by decide +kernel)))
  have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 5297035427 g5297035427 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 89 g89 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1163 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1163) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1163) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g59301371 : 59301371 ∈ P := S2 59301371 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 59301371 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 59301371 g59301371 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1187 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1187) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1187) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g626523937064728884681163 : 626523937064728884681163 ∈ P := S2 626523937064728884681163 gbp_626523937064728884681163 (by norm_num) (hnz (by norm_num)) (R 626523937064728884681163 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 626523937064728884681163 g626523937064728884681163 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1213 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1213) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1213) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g3777892251034479160417 : 3777892251034479160417 ∈ P := S2 3777892251034479160417 gbp_3777892251034479160417 (by norm_num) (hnz (by norm_num)) (R 3777892251034479160417 (gd (by decide +kernel)))
  have g52709 : 52709 ∈ P := S1 52709 (by norm_num) (by norm_num) (hnz (by norm_num)) 3777892251034479160417 g3777892251034479160417 (gd (by decide +kernel))
  have g719 : 719 ∈ P := S1 719 (by norm_num) (by norm_num) (hnz (by norm_num)) 3777892251034479160417 g3777892251034479160417 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 719 g719 52709 g52709 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1231 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1231) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1231) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5680156935617 : 5680156935617 ∈ P := S2 5680156935617 gbp_5680156935617 (by norm_num) (hnz (by norm_num)) (R 5680156935617 (gd (by decide +kernel)))
  have g20360299 : 20360299 ∈ P := S1 20360299 (by norm_num) (by norm_num) (hnz (by norm_num)) 5680156935617 g5680156935617 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 20360299 g20360299 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1297 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1297) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1297) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g155752053019 : 155752053019 ∈ P := S2 155752053019 gbp_155752053019 (by norm_num) (hnz (by norm_num)) (R 155752053019 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 155752053019 g155752053019 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1301 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1301) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1301) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g18216252210539 : 18216252210539 ∈ P := S2 18216252210539 gbp_18216252210539 (by norm_num) (hnz (by norm_num)) (R 18216252210539 (gd (by decide +kernel)))
  have g303604203509 : 303604203509 ∈ P := S1 303604203509 gbp_303604203509 (by norm_num) (hnz (by norm_num)) 18216252210539 g18216252210539 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 18216252210539 g18216252210539 303604203509 g303604203509 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1303 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1303) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1303) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g53204563686868873577 : 53204563686868873577 ∈ P := S2 53204563686868873577 gbp_53204563686868873577 (by norm_num) (hnz (by norm_num)) (R 53204563686868873577 (gd (by decide +kernel)))
  have g3793 : 3793 ∈ P := S1 3793 (by norm_num) (by norm_num) (hnz (by norm_num)) 53204563686868873577 g53204563686868873577 (gd (by decide +kernel))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 53204563686868873577 g53204563686868873577 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 3793 g3793 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1321 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1321) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1321) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g102725010187 : 102725010187 ∈ P := S2 102725010187 gbp_102725010187 (by norm_num) (hnz (by norm_num)) (R 102725010187 (gd (by decide +kernel)))
  exact absurd (S3 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 102725010187 g102725010187 617 g617 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1373 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1373) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1373) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g542204060920476295985452379 : 542204060920476295985452379 ∈ P := S2 542204060920476295985452379 gbp_542204060920476295985452379 (by norm_num) (hnz (by norm_num)) (R 542204060920476295985452379 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 542204060920476295985452379 g542204060920476295985452379 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1381 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1381) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1381) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g113738319658736238418567892099 : 113738319658736238418567892099 ∈ P := S2 113738319658736238418567892099 gbp_113738319658736238418567892099 (by norm_num) (hnz (by norm_num)) (R 113738319658736238418567892099 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 113738319658736238418567892099 g113738319658736238418567892099 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1423 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1423) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1423) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g16986794977 : 16986794977 ∈ P := S2 16986794977 gbp_16986794977 (by norm_num) (hnz (by norm_num)) (R 16986794977 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 16986794977 g16986794977 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1429 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1429) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1429) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1548733385688649 : 1548733385688649 ∈ P := S2 1548733385688649 gbp_1548733385688649 (by norm_num) (hnz (by norm_num)) (R 1548733385688649 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1548733385688649 g1548733385688649 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1447 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1447) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1447) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1238047460871066723939449 : 1238047460871066723939449 ∈ P := S2 1238047460871066723939449 gbp_1238047460871066723939449 (by norm_num) (hnz (by norm_num)) (R 1238047460871066723939449 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1238047460871066723939449 g1238047460871066723939449 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1453 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1453) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1453) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g52447489 : 52447489 ∈ P := S2 52447489 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 52447489 (gd (by decide +kernel)))
  have g1567 : 1567 ∈ P := S1 1567 (by norm_num) (by norm_num) (hnz (by norm_num)) 52447489 g52447489 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1567 g1567 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1471 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1471) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1471) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g87238974742151728369 : 87238974742151728369 ∈ P := S2 87238974742151728369 gbp_87238974742151728369 (by norm_num) (hnz (by norm_num)) (R 87238974742151728369 (gd (by decide +kernel)))
  have g1013 : 1013 ∈ P := S1 1013 (by norm_num) (by norm_num) (hnz (by norm_num)) 87238974742151728369 g87238974742151728369 (gd (by decide +kernel))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 1013 g1013 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1489 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1489) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1489) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g98860422229961209 : 98860422229961209 ∈ P := S2 98860422229961209 gbp_98860422229961209 (by norm_num) (hnz (by norm_num)) (R 98860422229961209 (gd (by decide +kernel)))
  have g12344417513 : 12344417513 ∈ P := S2 12344417513 gbp_12344417513 (by norm_num) (hnz (by norm_num)) (R 12344417513 (gd (by decide +kernel)))
  exact absurd (S3 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 12344417513 g12344417513 98860422229961209 g98860422229961209 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1543 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1543) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1543) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g45512329 : 45512329 ∈ P := S2 45512329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 45512329 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 45512329 g45512329 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1549 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1549) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1549) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1592062201 : 1592062201 ∈ P := S2 1592062201 gbp_1592062201 (by norm_num) (hnz (by norm_num)) (R 1592062201 (gd (by decide +kernel)))
  have g7439543 : 7439543 ∈ P := S1 7439543 (by norm_num) (by norm_num) (hnz (by norm_num)) 1592062201 g1592062201 (gd (by decide +kernel))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 7439543 g7439543 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 29 g29 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1553 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1553) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1553) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19846184569 : 19846184569 ∈ P := S2 19846184569 gbp_19846184569 (by norm_num) (hnz (by norm_num)) (R 19846184569 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 19846184569 g19846184569 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1619 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1619) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1619) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g4934253470059 : 4934253470059 ∈ P := S2 4934253470059 gbp_4934253470059 (by norm_num) (hnz (by norm_num)) (R 4934253470059 (gd (by decide +kernel)))
  have g1409134715929 : 1409134715929 ∈ P := S2 1409134715929 gbp_1409134715929 (by norm_num) (hnz (by norm_num)) (R 1409134715929 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1409134715929 g1409134715929 4934253470059 g4934253470059 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1637 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1637) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1637) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g49666564149465937 : 49666564149465937 ∈ P := S2 49666564149465937 gbp_49666564149465937 (by norm_num) (hnz (by norm_num)) (R 49666564149465937 (gd (by decide +kernel)))
  have g4705669 : 4705669 ∈ P := S1 4705669 (by norm_num) (by norm_num) (hnz (by norm_num)) 49666564149465937 g49666564149465937 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 4705669 g4705669 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1657 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1657) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1657) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10645257313 : 10645257313 ∈ P := S2 10645257313 gbp_10645257313 (by norm_num) (hnz (by norm_num)) (R 10645257313 (gd (by decide +kernel)))
  have g5322628657 : 5322628657 ∈ P := S1 5322628657 gbp_5322628657 (by norm_num) (hnz (by norm_num)) 10645257313 g10645257313 (gd (by decide +kernel))
  have g409 : 409 ∈ P := S1 409 (by norm_num) (by norm_num) (hnz (by norm_num)) 5322628657 g5322628657 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 409 g409 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1663 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1663) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1663) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g2581722618387947 : 2581722618387947 ∈ P := S2 2581722618387947 gbp_2581722618387947 (by norm_num) (hnz (by norm_num)) (R 2581722618387947 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2581722618387947 g2581722618387947 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1723 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1723) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1723) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g12209847761303531 : 12209847761303531 ∈ P := S2 12209847761303531 gbp_12209847761303531 (by norm_num) (hnz (by norm_num)) (R 12209847761303531 (gd (by decide +kernel)))
  have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 12209847761303531 g12209847761303531 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1747 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1747) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1747) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g1016572313 : 1016572313 ∈ P := S2 1016572313 gbp_1016572313 (by norm_num) (hnz (by norm_num)) (R 1016572313 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 1016572313 g1016572313 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1783 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1783) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1783) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g26617305107 : 26617305107 ∈ P := S2 26617305107 gbp_26617305107 (by norm_num) (hnz (by norm_num)) (R 26617305107 (gd (by decide +kernel)))
  have g2218108759 : 2218108759 ∈ P := S1 2218108759 gbp_2218108759 (by norm_num) (hnz (by norm_num)) 26617305107 g26617305107 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2218108759 g2218108759 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1811 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1811) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1811) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g55137707 : 55137707 ∈ P := S2 55137707 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 55137707 (gd (by decide +kernel)))
  have g1861 : 1861 ∈ P := S1 1861 (by norm_num) (by norm_num) (hnz (by norm_num)) 55137707 g55137707 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1861 g1861 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1831 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1831) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1831) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g44752800766129247787974857 : 44752800766129247787974857 ∈ P := S2 44752800766129247787974857 gbp_44752800766129247787974857 (by norm_num) (hnz (by norm_num)) (R 44752800766129247787974857 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 44752800766129247787974857 g44752800766129247787974857 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1847 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1847) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1847) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g793755076759499 : 793755076759499 ∈ P := S2 793755076759499 gbp_793755076759499 (by norm_num) (hnz (by norm_num)) (R 793755076759499 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 793755076759499 g793755076759499 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1861 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1861) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1861) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g46063260642243739 : 46063260642243739 ∈ P := S2 46063260642243739 gbp_46063260642243739 (by norm_num) (hnz (by norm_num)) (R 46063260642243739 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 46063260642243739 g46063260642243739 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1867 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1867) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1867) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g78779287436921 : 78779287436921 ∈ P := S2 78779287436921 gbp_78779287436921 (by norm_num) (hnz (by norm_num)) (R 78779287436921 (gd (by decide +kernel)))
  have g453020089 : 453020089 ∈ P := S1 453020089 gbp_453020089 (by norm_num) (hnz (by norm_num)) 78779287436921 g78779287436921 (gd (by decide +kernel))
  have g239827826219 : 239827826219 ∈ P := S2 239827826219 gbp_239827826219 (by norm_num) (hnz (by norm_num)) (R 239827826219 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 239827826219 g239827826219 453020089 g453020089 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1877 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1877) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1877) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g329790326521 : 329790326521 ∈ P := S2 329790326521 gbp_329790326521 (by norm_num) (hnz (by norm_num)) (R 329790326521 (gd (by decide +kernel)))
  have g164895163261 : 164895163261 ∈ P := S1 164895163261 gbp_164895163261 (by norm_num) (hnz (by norm_num)) 329790326521 g329790326521 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 164895163261 g164895163261 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1879 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1879) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1879) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1522229335747 : 1522229335747 ∈ P := S2 1522229335747 gbp_1522229335747 (by norm_num) (hnz (by norm_num)) (R 1522229335747 (gd (by decide +kernel)))
  have g121421 : 121421 ∈ P := S1 121421 (by norm_num) (by norm_num) (hnz (by norm_num)) 1522229335747 g1522229335747 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 121421 g121421 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1901 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1901) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1901) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g1171910075673564673 : 1171910075673564673 ∈ P := S2 1171910075673564673 gbp_1171910075673564673 (by norm_num) (hnz (by norm_num)) (R 1171910075673564673 (gd (by decide +kernel)))
  have g12079939 : 12079939 ∈ P := S1 12079939 (by norm_num) (by norm_num) (hnz (by norm_num)) 1171910075673564673 g1171910075673564673 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12079939 g12079939 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1907 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1907) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1907) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g977101033 : 977101033 ∈ P := S2 977101033 gbp_977101033 (by norm_num) (hnz (by norm_num)) (R 977101033 (gd (by decide +kernel)))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 977101033 g977101033 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 977101033 g977101033 13 g13 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1951 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1951) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1951) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g40248121401154887811 : 40248121401154887811 ∈ P := S2 40248121401154887811 gbp_40248121401154887811 (by norm_num) (hnz (by norm_num)) (R 40248121401154887811 (gd (by decide +kernel)))
  have g1390288661 : 1390288661 ∈ P := S1 1390288661 gbp_1390288661 (by norm_num) (hnz (by norm_num)) 40248121401154887811 g40248121401154887811 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1390288661 g1390288661 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1997 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1997) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1997) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g232930081 : 232930081 ∈ P := S2 232930081 gbp_232930081 (by norm_num) (hnz (by norm_num)) (R 232930081 (gd (by decide +kernel)))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 232930081 g232930081 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_1999 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (1999) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (1999) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g149239540543549140033403 : 149239540543549140033403 ∈ P := S2 149239540543549140033403 gbp_149239540543549140033403 (by norm_num) (hnz (by norm_num)) (R 149239540543549140033403 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 149239540543549140033403 g149239540543549140033403 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2039 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2039) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2039) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g9541130609089 : 9541130609089 ∈ P := S2 9541130609089 gbp_9541130609089 (by norm_num) (hnz (by norm_num)) (R 9541130609089 (gd (by decide +kernel)))
  have g7512701267 : 7512701267 ∈ P := S1 7512701267 gbp_7512701267 (by norm_num) (hnz (by norm_num)) 9541130609089 g9541130609089 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 7512701267 g7512701267 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2053 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2053) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2053) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g13466353763 : 13466353763 ∈ P := S2 13466353763 gbp_13466353763 (by norm_num) (hnz (by norm_num)) (R 13466353763 (gd (by decide +kernel)))
  have g2884823 : 2884823 ∈ P := S1 2884823 (by norm_num) (by norm_num) (hnz (by norm_num)) 13466353763 g13466353763 (gd (by decide +kernel))
  exact absurd (S3 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 13466353763 g13466353763 2884823 g2884823 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2063 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2063) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2063) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g122530012063067729 : 122530012063067729 ∈ P := S2 122530012063067729 gbp_122530012063067729 (by norm_num) (hnz (by norm_num)) (R 122530012063067729 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 122530012063067729 g122530012063067729 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2083 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2083) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2083) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g104616593 : 104616593 ∈ P := S2 104616593 gbp_104616593 (by norm_num) (hnz (by norm_num)) (R 104616593 (gd (by decide +kernel)))
  have g109661 : 109661 ∈ P := S1 109661 (by norm_num) (by norm_num) (hnz (by norm_num)) 104616593 g104616593 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 109661 g109661 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2087 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2087) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2087) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (hnz (by norm_num)) 617 g617 (gd (by decide +kernel))
  have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 103 g103 (gd (by decide +kernel))
  have g2143284658318092077409348811 : 2143284658318092077409348811 ∈ P := S2 2143284658318092077409348811 gbp_2143284658318092077409348811 (by norm_num) (hnz (by norm_num)) (R 2143284658318092077409348811 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 2143284658318092077409348811 g2143284658318092077409348811 13 g13 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2089 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2089) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2089) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g76106449 : 76106449 ∈ P := S2 76106449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 76106449 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 76106449 g76106449 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2131 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2131) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2131) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g18717206486633 : 18717206486633 ∈ P := S2 18717206486633 gbp_18717206486633 (by norm_num) (hnz (by norm_num)) (R 18717206486633 (gd (by decide +kernel)))
  have g881 : 881 ∈ P := S1 881 (by norm_num) (by norm_num) (hnz (by norm_num)) 18717206486633 g18717206486633 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 881 g881 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2143 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2143) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2143) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g115734859 : 115734859 ∈ P := S2 115734859 gbp_115734859 (by norm_num) (hnz (by norm_num)) (R 115734859 (gd (by decide +kernel)))
  have g42239 : 42239 ∈ P := S1 42239 (by norm_num) (by norm_num) (hnz (by norm_num)) 115734859 g115734859 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 115734859 g115734859 42239 g42239 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2179 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2179) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2179) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g243535603793 : 243535603793 ∈ P := S2 243535603793 gbp_243535603793 (by norm_num) (hnz (by norm_num)) (R 243535603793 (gd (by decide +kernel)))
  have g5798466757 : 5798466757 ∈ P := S1 5798466757 gbp_5798466757 (by norm_num) (hnz (by norm_num)) 243535603793 g243535603793 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 243535603793 g243535603793 5798466757 g5798466757 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2207 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2207) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2207) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2986866089847401 : 2986866089847401 ∈ P := S2 2986866089847401 gbp_2986866089847401 (by norm_num) (hnz (by norm_num)) (R 2986866089847401 (gd (by decide +kernel)))
  have g44969833 : 44969833 ∈ P := S2 44969833 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 44969833 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 44969833 g44969833 2986866089847401 g2986866089847401 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2287 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2287) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2287) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g140623057 : 140623057 ∈ P := S2 140623057 gbp_140623057 (by norm_num) (hnz (by norm_num)) (R 140623057 (gd (by decide +kernel)))
  have g3057023 : 3057023 ∈ P := S1 3057023 (by norm_num) (by norm_num) (hnz (by norm_num)) 140623057 g140623057 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 3057023 g3057023 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2311 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2311) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2311) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2294473067658889427 : 2294473067658889427 ∈ P := S2 2294473067658889427 gbp_2294473067658889427 (by norm_num) (hnz (by norm_num)) (R 2294473067658889427 (gd (by decide +kernel)))
  have g257214817 : 257214817 ∈ P := S1 257214817 gbp_257214817 (by norm_num) (hnz (by norm_num)) 2294473067658889427 g2294473067658889427 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 257214817 g257214817 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2371 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2371) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2371) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g60538279723351490656499 : 60538279723351490656499 ∈ P := S2 60538279723351490656499 gbp_60538279723351490656499 (by norm_num) (hnz (by norm_num)) (R 60538279723351490656499 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 60538279723351490656499 g60538279723351490656499 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2389 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2389) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2389) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1222886099 : 1222886099 ∈ P := S2 1222886099 gbp_1222886099 (by norm_num) (hnz (by norm_num)) (R 1222886099 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1222886099 g1222886099 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2411 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2411) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2411) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g74878248587 : 74878248587 ∈ P := S2 74878248587 gbp_74878248587 (by norm_num) (hnz (by norm_num)) (R 74878248587 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 74878248587 g74878248587 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2417 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2417) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2417) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g11043040569992611 : 11043040569992611 ∈ P := S2 11043040569992611 gbp_11043040569992611 (by norm_num) (hnz (by norm_num)) (R 11043040569992611 (gd (by decide +kernel)))
  have g61 : 61 ∈ P := S1 61 (by norm_num) (by norm_num) (hnz (by norm_num)) 11043040569992611 g11043040569992611 (gd (by decide +kernel))
  exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 11043040569992611 g11043040569992611 61 g61 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2423 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2423) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2423) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g18035401300978211 : 18035401300978211 ∈ P := S2 18035401300978211 gbp_18035401300978211 (by norm_num) (hnz (by norm_num)) (R 18035401300978211 (gd (by decide +kernel)))
  have g166994456490539 : 166994456490539 ∈ P := S1 166994456490539 gbp_166994456490539 (by norm_num) (hnz (by norm_num)) 18035401300978211 g18035401300978211 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 166994456490539 g166994456490539 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2437 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2437) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2437) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g90388442024017 : 90388442024017 ∈ P := S2 90388442024017 gbp_90388442024017 (by norm_num) (hnz (by norm_num)) (R 90388442024017 (gd (by decide +kernel)))
  have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 90388442024017 g90388442024017 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2473 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2473) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2473) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g277470601 : 277470601 ∈ P := S2 277470601 gbp_277470601 (by norm_num) (hnz (by norm_num)) (R 277470601 (gd (by decide +kernel)))
  have g138735301 : 138735301 ∈ P := S1 138735301 gbp_138735301 (by norm_num) (hnz (by norm_num)) 277470601 g277470601 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 138735301 g138735301 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2521 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2521) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2521) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2430448959483187 : 2430448959483187 ∈ P := S2 2430448959483187 gbp_2430448959483187 (by norm_num) (hnz (by norm_num)) (R 2430448959483187 (gd (by decide +kernel)))
  have g5573809993 : 5573809993 ∈ P := S2 5573809993 gbp_5573809993 (by norm_num) (hnz (by norm_num)) (R 5573809993 (gd (by decide +kernel)))
  exact absurd (S3 47 (by norm_num) (by norm_num) (hnz (by norm_num)) 5573809993 g5573809993 2430448959483187 g2430448959483187 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2531 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2531) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2531) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g491560697 : 491560697 ∈ P := S2 491560697 gbp_491560697 (by norm_num) (hnz (by norm_num)) (R 491560697 (gd (by decide +kernel)))
  have g36107 : 36107 ∈ P := S1 36107 (by norm_num) (by norm_num) (hnz (by norm_num)) 491560697 g491560697 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 36107 g36107 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2557 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2557) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2557) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2200518343112291 : 2200518343112291 ∈ P := S2 2200518343112291 gbp_2200518343112291 (by norm_num) (hnz (by norm_num)) (R 2200518343112291 (gd (by decide +kernel)))
  have g155612167241 : 155612167241 ∈ P := S2 155612167241 gbp_155612167241 (by norm_num) (hnz (by norm_num)) (R 155612167241 (gd (by decide +kernel)))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 155612167241 g155612167241 2200518343112291 g2200518343112291 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2591 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2591) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2591) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g20946695947 : 20946695947 ∈ P := S2 20946695947 gbp_20946695947 (by norm_num) (hnz (by norm_num)) (R 20946695947 (gd (by decide +kernel)))
  have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 20946695947 g20946695947 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2621 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2621) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2621) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g43604081609419 : 43604081609419 ∈ P := S2 43604081609419 gbp_43604081609419 (by norm_num) (hnz (by norm_num)) (R 43604081609419 (gd (by decide +kernel)))
  have g389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (hnz (by norm_num)) 43604081609419 g43604081609419 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 43604081609419 g43604081609419 389 g389 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2633 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2633) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2633) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g215884937 : 215884937 ∈ P := S2 215884937 gbp_215884937 (by norm_num) (hnz (by norm_num)) (R 215884937 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 215884937 g215884937 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2659 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2659) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2659) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g56912491481 : 56912491481 ∈ P := S2 56912491481 gbp_56912491481 (by norm_num) (hnz (by norm_num)) (R 56912491481 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 56912491481 g56912491481 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2663 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2663) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2663) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g135065727810019 : 135065727810019 ∈ P := S2 135065727810019 gbp_135065727810019 (by norm_num) (hnz (by norm_num)) (R 135065727810019 (gd (by decide +kernel)))
  have g4861 : 4861 ∈ P := S1 4861 (by norm_num) (by norm_num) (hnz (by norm_num)) 135065727810019 g135065727810019 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 4861 g4861 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2671 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2671) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2671) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g55972003226627 : 55972003226627 ∈ P := S2 55972003226627 gbp_55972003226627 (by norm_num) (hnz (by norm_num)) (R 55972003226627 (gd (by decide +kernel)))
  have g569 : 569 ∈ P := S1 569 (by norm_num) (by norm_num) (hnz (by norm_num)) 55972003226627 g55972003226627 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 569 g569 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2677 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2677) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2677) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g98771333443337 : 98771333443337 ∈ P := S2 98771333443337 gbp_98771333443337 (by norm_num) (hnz (by norm_num)) (R 98771333443337 (gd (by decide +kernel)))
  have g16461888907223 : 16461888907223 ∈ P := S1 16461888907223 gbp_16461888907223 (by norm_num) (hnz (by norm_num)) 98771333443337 g98771333443337 (gd (by decide +kernel))
  have g109 : 109 ∈ P := S1 109 (by norm_num) (by norm_num) (hnz (by norm_num)) 16461888907223 g16461888907223 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 109 g109 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2683 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2683) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2683) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g435024462708259 : 435024462708259 ∈ P := S2 435024462708259 gbp_435024462708259 (by norm_num) (hnz (by norm_num)) (R 435024462708259 (gd (by decide +kernel)))
  have g250398288859 : 250398288859 ∈ P := S2 250398288859 gbp_250398288859 (by norm_num) (hnz (by norm_num)) (R 250398288859 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 250398288859 g250398288859 435024462708259 g435024462708259 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2687 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2687) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2687) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g24273514517851107259627489 : 24273514517851107259627489 ∈ P := S2 24273514517851107259627489 gbp_24273514517851107259627489 (by norm_num) (hnz (by norm_num)) (R 24273514517851107259627489 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 24273514517851107259627489 g24273514517851107259627489 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2713 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2713) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2713) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g24613155461651 : 24613155461651 ∈ P := S2 24613155461651 gbp_24613155461651 (by norm_num) (hnz (by norm_num)) (R 24613155461651 (gd (by decide +kernel)))
  have g1865839 : 1865839 ∈ P := S1 1865839 (by norm_num) (by norm_num) (hnz (by norm_num)) 24613155461651 g24613155461651 (gd (by decide +kernel))
  have g1099289 : 1099289 ∈ P := S1 1099289 (by norm_num) (by norm_num) (hnz (by norm_num)) 24613155461651 g24613155461651 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1099289 g1099289 1865839 g1865839 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2729 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2729) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2729) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g356573483576567539 : 356573483576567539 ∈ P := S2 356573483576567539 gbp_356573483576567539 (by norm_num) (hnz (by norm_num)) (R 356573483576567539 (gd (by decide +kernel)))
  exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 356573483576567539 g356573483576567539 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2749 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2749) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2749) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g3566955543654474898601 : 3566955543654474898601 ∈ P := S2 3566955543654474898601 gbp_3566955543654474898601 (by norm_num) (hnz (by norm_num)) (R 3566955543654474898601 (gd (by decide +kernel)))
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 3566955543654474898601 g3566955543654474898601 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2777 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2777) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2777) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g159394272162739049 : 159394272162739049 ∈ P := S2 159394272162739049 gbp_159394272162739049 (by norm_num) (hnz (by norm_num)) (R 159394272162739049 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 159394272162739049 g159394272162739049 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2797 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2797) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2797) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g19182338609193979 : 19182338609193979 ∈ P := S2 19182338609193979 gbp_19182338609193979 (by norm_num) (hnz (by norm_num)) (R 19182338609193979 (gd (by decide +kernel)))
  have g3527 : 3527 ∈ P := S1 3527 (by norm_num) (by norm_num) (hnz (by norm_num)) 19182338609193979 g19182338609193979 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 3527 g3527 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2833 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2833) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2833) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g11455360153 : 11455360153 ∈ P := S2 11455360153 gbp_11455360153 (by norm_num) (hnz (by norm_num)) (R 11455360153 (gd (by decide +kernel)))
  have g818240011 : 818240011 ∈ P := S1 818240011 gbp_818240011 (by norm_num) (hnz (by norm_num)) 11455360153 g11455360153 (gd (by decide +kernel))
  have g89 : 89 ∈ P := S1 89 (by norm_num) (by norm_num) (hnz (by norm_num)) 818240011 g818240011 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 89 g89 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2879 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2879) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2879) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g130384153 : 130384153 ∈ P := S2 130384153 gbp_130384153 (by norm_num) (hnz (by norm_num)) (R 130384153 (gd (by decide +kernel)))
  have g17749 : 17749 ∈ P := S1 17749 (by norm_num) (by norm_num) (hnz (by norm_num)) 130384153 g130384153 (gd (by decide +kernel))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 17749 g17749 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2971 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2971) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2971) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g2632632811 : 2632632811 ∈ P := S2 2632632811 gbp_2632632811 (by norm_num) (hnz (by norm_num)) (R 2632632811 (gd (by decide +kernel)))
  have g658158203 : 658158203 ∈ P := S1 658158203 gbp_658158203 (by norm_num) (hnz (by norm_num)) 2632632811 g2632632811 (gd (by decide +kernel))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 658158203 g658158203 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_2999 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (2999) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (2999) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10630249234531161631644616499 : 10630249234531161631644616499 ∈ P := S2 10630249234531161631644616499 gbp_10630249234531161631644616499 (by norm_num) (hnz (by norm_num)) (R 10630249234531161631644616499 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 10630249234531161631644616499 g10630249234531161631644616499 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3001 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3001) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3001) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g46935641 : 46935641 ∈ P := S2 46935641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 46935641 (gd (by decide +kernel)))
  have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 46935641 g46935641 (gd (by decide +kernel))
  have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 37 g37 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3019 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3019) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3019) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g44999834993257 : 44999834993257 ∈ P := S2 44999834993257 gbp_44999834993257 (by norm_num) (hnz (by norm_num)) (R 44999834993257 (gd (by decide +kernel)))
  have g277 : 277 ∈ P := S1 277 (by norm_num) (by norm_num) (hnz (by norm_num)) 44999834993257 g44999834993257 (gd (by decide +kernel))
  have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 277 g277 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 139 g139 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3049 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3049) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3049) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g42246252507441315337 : 42246252507441315337 ∈ P := S2 42246252507441315337 gbp_42246252507441315337 (by norm_num) (hnz (by norm_num)) (R 42246252507441315337 (gd (by decide +kernel)))
  exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 42246252507441315337 g42246252507441315337 398581 g398581 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3083 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3083) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3083) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g25201499013751889 : 25201499013751889 ∈ P := S2 25201499013751889 gbp_25201499013751889 (by norm_num) (hnz (by norm_num)) (R 25201499013751889 (gd (by decide +kernel)))
  exact S6 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 25201499013751889 g25201499013751889 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3109 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3109) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3109) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g127647692666371 : 127647692666371 ∈ P := S2 127647692666371 gbp_127647692666371 (by norm_num) (hnz (by norm_num)) (R 127647692666371 (gd (by decide +kernel)))
  have g191089360279 : 191089360279 ∈ P := S1 191089360279 gbp_191089360279 (by norm_num) (hnz (by norm_num)) 127647692666371 g127647692666371 (gd (by decide +kernel))
  have g167 : 167 ∈ P := S1 167 (by norm_num) (by norm_num) (hnz (by norm_num)) 127647692666371 g127647692666371 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 167 g167 191089360279 g191089360279 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3163 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3163) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3163) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1800986897 : 1800986897 ∈ P := S2 1800986897 gbp_1800986897 (by norm_num) (hnz (by norm_num)) (R 1800986897 (gd (by decide +kernel)))
  have g300164483 : 300164483 ∈ P := S1 300164483 gbp_300164483 (by norm_num) (hnz (by norm_num)) 1800986897 g1800986897 (gd (by decide +kernel))
  have g14029 : 14029 ∈ P := S1 14029 (by norm_num) (by norm_num) (hnz (by norm_num)) 300164483 g300164483 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 14029 g14029 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3187 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3187) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3187) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g140961011 : 140961011 ∈ P := S2 140961011 gbp_140961011 (by norm_num) (hnz (by norm_num)) (R 140961011 (gd (by decide +kernel)))
  have g84509 : 84509 ∈ P := S1 84509 (by norm_num) (by norm_num) (hnz (by norm_num)) 140961011 g140961011 (gd (by decide +kernel))
  have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 140961011 g140961011 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 139 g139 84509 g84509 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3251 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3251) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3251) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g303636899 : 303636899 ∈ P := S2 303636899 gbp_303636899 (by norm_num) (hnz (by norm_num)) (R 303636899 (gd (by decide +kernel)))
  exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 303636899 g303636899 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3257 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3257) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3257) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (gd (by decide +kernel))
  have g5967000268841 : 5967000268841 ∈ P := S2 5967000268841 gbp_5967000268841 (by norm_num) (hnz (by norm_num)) (R 5967000268841 (gd (by decide +kernel)))
  have g20809 : 20809 ∈ P := S1 20809 (by norm_num) (by norm_num) (hnz (by norm_num)) 5967000268841 g5967000268841 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 20809 g20809 19 g19 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3259 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3259) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3259) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6413534889097489 : 6413534889097489 ∈ P := S2 6413534889097489 gbp_6413534889097489 (by norm_num) (hnz (by norm_num)) (R 6413534889097489 (gd (by decide +kernel)))
  have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 6413534889097489 g6413534889097489 (gd (by decide +kernel))
  exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 6413534889097489 g6413534889097489 41 g41 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3271 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3271) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3271) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g16343351415278579 : 16343351415278579 ∈ P := S2 16343351415278579 gbp_16343351415278579 (by norm_num) (hnz (by norm_num)) (R 16343351415278579 (gd (by decide +kernel)))
  exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 16343351415278579 g16343351415278579 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3319 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3319) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3319) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g1421083914337152785803 : 1421083914337152785803 ∈ P := S2 1421083914337152785803 gbp_1421083914337152785803 (by norm_num) (hnz (by norm_num)) (R 1421083914337152785803 (gd (by decide +kernel)))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1421083914337152785803 g1421083914337152785803 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3343 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3343) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3343) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g834307696081 : 834307696081 ∈ P := S2 834307696081 gbp_834307696081 (by norm_num) (hnz (by norm_num)) (R 834307696081 (gd (by decide +kernel)))
  have g8111 : 8111 ∈ P := S1 8111 (by norm_num) (by norm_num) (hnz (by norm_num)) 834307696081 g834307696081 (gd (by decide +kernel))
  exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 8111 g8111 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3463 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3463) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3463) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g25639297067 : 25639297067 ∈ P := S2 25639297067 gbp_25639297067 (by norm_num) (hnz (by norm_num)) (R 25639297067 (gd (by decide +kernel)))
  have g269 : 269 ∈ P := S1 269 (by norm_num) (by norm_num) (hnz (by norm_num)) 25639297067 g25639297067 (gd (by decide +kernel))
  have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 25639297067 g25639297067 (gd (by decide +kernel))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 29 g29 269 g269 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3499 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3499) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3499) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g6349672641329 : 6349672641329 ∈ P := S2 6349672641329 gbp_6349672641329 (by norm_num) (hnz (by norm_num)) (R 6349672641329 (gd (by decide +kernel)))
  have g503269084739 : 503269084739 ∈ P := S2 503269084739 gbp_503269084739 (by norm_num) (hnz (by norm_num)) (R 503269084739 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 503269084739 g503269084739 6349672641329 g6349672641329 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3527 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3527) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3527) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g10560076335099259 : 10560076335099259 ∈ P := S2 10560076335099259 gbp_10560076335099259 (by norm_num) (hnz (by norm_num)) (R 10560076335099259 (gd (by decide +kernel)))
  have g10115300083529 : 10115300083529 ∈ P := S2 10115300083529 gbp_10115300083529 (by norm_num) (hnz (by norm_num)) (R 10115300083529 (gd (by decide +kernel)))
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 10115300083529 g10115300083529 10560076335099259 g10560076335099259 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3541 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3541) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3541) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g569572831523 : 569572831523 ∈ P := S2 569572831523 gbp_569572831523 (by norm_num) (hnz (by norm_num)) (R 569572831523 (gd (by decide +kernel)))
  have g47464402627 : 47464402627 ∈ P := S1 47464402627 gbp_47464402627 (by norm_num) (hnz (by norm_num)) 569572831523 g569572831523 (gd (by decide +kernel))
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  exact absurd (S3 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 47464402627 g47464402627 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3557 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3557) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3557) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g5272503459827 : 5272503459827 ∈ P := S2 5272503459827 gbp_5272503459827 (by norm_num) (hnz (by norm_num)) (R 5272503459827 (gd (by decide +kernel)))
  have g468954881 : 468954881 ∈ P := S2 468954881 gbp_468954881 (by norm_num) (hnz (by norm_num)) (R 468954881 (gd (by decide +kernel)))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 468954881 g468954881 5272503459827 g5272503459827 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3559 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3559) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3559) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g913672095314742083 : 913672095314742083 ∈ P := S2 913672095314742083 gbp_913672095314742083 (by norm_num) (hnz (by norm_num)) (R 913672095314742083 (gd (by decide +kernel)))
  have g97 : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (hnz (by norm_num)) 913672095314742083 g913672095314742083 (gd (by decide +kernel))
  exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 97 g97 (gd (by decide +kernel))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem gbk_3607 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hd : 2 ^ (3607) + 1 ∣ 2 ^ m + 1) : False := by
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) := prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have R : ∀ x : ℕ, x ∣ 2 ^ (3607) + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g157400574230808205685033 : 157400574230808205685033 ∈ P := S2 157400574230808205685033 gbp_157400574230808205685033 (by norm_num) (hnz (by norm_num)) (R 157400574230808205685033 (gd (by decide +kernel)))
  have g215862943 : 215862943 ∈ P := S1 215862943 gbp_215862943 (by norm_num) (hnz (by norm_num)) 157400574230808205685033 g157400574230808205685033 (gd (by decide +kernel))
  have g467640337 : 467640337 ∈ P := S2 467640337 gbp_467640337 (by norm_num) (hnz (by norm_num)) (R 467640337 (gd (by decide +kernel)))
  exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 467640337 g467640337 215862943 g215862943 (gd (by decide +kernel)) (gd (by decide +kernel))) (by norm_num)

theorem gbc_0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hodd : m % 2 = 1) (q : ℕ) (hs : q ∈ ([431, 463, 491, 521, 547, 563, 571, 601, 643, 691, 709, 733] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_431 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_463 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_491 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_521 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_547 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_563 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_571 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_601 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_643 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_691 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_709 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_733 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))

theorem gbc_1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hodd : m % 2 = 1) (q : ℕ) (hs : q ∈ ([757, 761, 811, 829, 839, 863, 907, 953, 983, 1019, 1033, 1051] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_757 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_761 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_811 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_829 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_839 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_863 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_907 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_953 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_983 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1019 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1033 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1051 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))

theorem gbc_2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hodd : m % 2 = 1) (q : ℕ) (hs : q ∈ ([1069, 1087, 1091, 1109, 1117, 1129, 1163, 1187, 1213, 1231, 1297, 1301] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_1069 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1087 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1091 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1109 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1117 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1129 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1163 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1187 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1213 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1231 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1297 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1301 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))

theorem gbc_3 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hodd : m % 2 = 1) (q : ℕ) (hs : q ∈ ([1303, 1321, 1373, 1381, 1423, 1429, 1447, 1453, 1471, 1489, 1543, 1549] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_1303 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1321 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1373 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1381 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1423 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1429 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1447 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1453 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1471 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1489 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1543 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1549 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))

theorem gbc_4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hodd : m % 2 = 1) (q : ℕ) (hs : q ∈ ([1553, 1619, 1637, 1657, 1663, 1723, 1747, 1783, 1811, 1831, 1847, 1861] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_1553 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1619 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1637 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1657 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1663 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1723 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1747 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1783 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1811 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1831 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1847 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1861 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))

theorem gbc_5 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hodd : m % 2 = 1) (q : ℕ) (hs : q ∈ ([1867, 1877, 1879, 1901, 1907, 1951, 1997, 1999, 2039, 2053, 2063, 2083] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_1867 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1877 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1879 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1901 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1907 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1951 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1997 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_1999 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2039 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2053 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2063 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2083 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))

theorem gbc_6 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hodd : m % 2 = 1) (q : ℕ) (hs : q ∈ ([2087, 2089, 2131, 2143, 2179, 2207, 2287, 2311, 2371, 2389, 2411, 2417] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_2087 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2089 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2131 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2143 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2179 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2207 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2287 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2311 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2371 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2389 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2411 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2417 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))

theorem gbc_7 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hodd : m % 2 = 1) (q : ℕ) (hs : q ∈ ([2423, 2437, 2473, 2521, 2531, 2557, 2591, 2621, 2633, 2659, 2663, 2671] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_2423 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2437 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2473 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2521 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2531 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2557 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2591 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2621 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2633 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2659 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2663 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2671 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))

theorem gbc_8 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hodd : m % 2 = 1) (q : ℕ) (hs : q ∈ ([2677, 2683, 2687, 2713, 2729, 2749, 2777, 2797, 2833, 2879, 2971, 2999] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_2677 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2683 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2687 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2713 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2729 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2749 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2777 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2797 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2833 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2879 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2971 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_2999 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))

theorem gbc_9 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hodd : m % 2 = 1) (q : ℕ) (hs : q ∈ ([3001, 3019, 3049, 3083, 3109, 3163, 3187, 3251, 3257, 3259, 3271, 3319] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_3001 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3019 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3049 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3083 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3109 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3163 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3187 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3251 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3257 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3259 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3271 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3319 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))

theorem gbc_10 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hodd : m % 2 = 1) (q : ℕ) (hs : q ∈ ([3343, 3463, 3499, 3527, 3541, 3557, 3559, 3607] : List ℕ)) (hqa : q ∣ m) : False := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact gbk_3343 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3463 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3499 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3527 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3541 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3557 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3559 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))
  · exact gbk_3607 hP hzP E (two_pow_add_one_dvd_of_odd_mul (odd_mul_of_dvd_odd hodd (by norm_num) hqa))

theorem gb_killS {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p)
    (hodd : m % 2 = 1) (q : ℕ) (hs : q ∈ ([431, 463, 491, 521, 547, 563, 571, 601, 643, 691, 709, 733, 757, 761, 811, 829, 839, 863, 907, 953, 983, 1019, 1033, 1051, 1069, 1087, 1091, 1109, 1117, 1129, 1163, 1187, 1213, 1231, 1297, 1301, 1303, 1321, 1373, 1381, 1423, 1429, 1447, 1453, 1471, 1489, 1543, 1549, 1553, 1619, 1637, 1657, 1663, 1723, 1747, 1783, 1811, 1831, 1847, 1861, 1867, 1877, 1879, 1901, 1907, 1951, 1997, 1999, 2039, 2053, 2063, 2083, 2087, 2089, 2131, 2143, 2179, 2207, 2287, 2311, 2371, 2389, 2411, 2417, 2423, 2437, 2473, 2521, 2531, 2557, 2591, 2621, 2633, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2749, 2777, 2797, 2833, 2879, 2971, 2999, 3001, 3019, 3049, 3083, 3109, 3163, 3187, 3251, 3257, 3259, 3271, 3319, 3343, 3463, 3499, 3527, 3541, 3557, 3559, 3607] : List ℕ)) (hqa : q ∣ m) : False := by
  have hs' : q ∈ ([431, 463, 491, 521, 547, 563, 571, 601, 643, 691, 709, 733] : List ℕ) ++ ([757, 761, 811, 829, 839, 863, 907, 953, 983, 1019, 1033, 1051] : List ℕ) ++ ([1069, 1087, 1091, 1109, 1117, 1129, 1163, 1187, 1213, 1231, 1297, 1301] : List ℕ) ++ ([1303, 1321, 1373, 1381, 1423, 1429, 1447, 1453, 1471, 1489, 1543, 1549] : List ℕ) ++ ([1553, 1619, 1637, 1657, 1663, 1723, 1747, 1783, 1811, 1831, 1847, 1861] : List ℕ) ++ ([1867, 1877, 1879, 1901, 1907, 1951, 1997, 1999, 2039, 2053, 2063, 2083] : List ℕ) ++ ([2087, 2089, 2131, 2143, 2179, 2207, 2287, 2311, 2371, 2389, 2411, 2417] : List ℕ) ++ ([2423, 2437, 2473, 2521, 2531, 2557, 2591, 2621, 2633, 2659, 2663, 2671] : List ℕ) ++ ([2677, 2683, 2687, 2713, 2729, 2749, 2777, 2797, 2833, 2879, 2971, 2999] : List ℕ) ++ ([3001, 3019, 3049, 3083, 3109, 3163, 3187, 3251, 3257, 3259, 3271, 3319] : List ℕ) ++ ([3343, 3463, 3499, 3527, 3541, 3557, 3559, 3607] : List ℕ) := hs
  simp only [List.mem_append] at hs'
  rcases hs' with (((((((((c0 | c1) | c2) | c3) | c4) | c5) | c6) | c7) | c8) | c9) | c10
  · exact gbc_0 hP hzP E hodd q c0 hqa
  · exact gbc_1 hP hzP E hodd q c1 hqa
  · exact gbc_2 hP hzP E hodd q c2 hqa
  · exact gbc_3 hP hzP E hodd q c3 hqa
  · exact gbc_4 hP hzP E hodd q c4 hqa
  · exact gbc_5 hP hzP E hodd q c5 hqa
  · exact gbc_6 hP hzP E hodd q c6 hqa
  · exact gbc_7 hP hzP E hodd q c7 hqa
  · exact gbc_8 hP hzP E hodd q c8 hqa
  · exact gbc_9 hP hzP E hodd q c9 hqa
  · exact gbc_10 hP hzP E hodd q c10 hqa

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨A1 + A2, fun n h hiff he hodd hlo h357 hb hdv hl hx hcard => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  rw [he, ha] at E
  have hSKR : ∀ q ∈ ([401, 409, 431, 457, 463, 487, 491, 503, 521, 547, 563, 571, 593, 601, 613, 619, 643, 691, 701, 709, 733, 739, 757, 761, 811, 827, 829, 839, 857, 863, 907, 953, 983, 1019, 1031, 1033, 1051, 1061, 1063, 1069, 1087, 1091, 1109, 1117, 1123, 1129, 1163, 1187, 1213, 1217, 1231, 1259, 1291, 1297, 1301, 1303, 1321, 1373, 1381, 1423, 1429, 1433, 1447, 1453, 1459, 1471, 1489, 1543, 1549, 1553, 1583, 1597, 1607, 1619, 1637, 1657, 1663, 1693, 1697, 1709, 1723, 1741, 1747, 1753, 1777, 1783, 1787, 1801, 1811, 1831, 1847, 1861, 1867, 1873, 1877, 1879, 1901, 1907, 1913, 1931, 1951, 1993, 1997, 1999, 2003, 2011, 2039, 2053, 2063, 2083, 2087, 2089, 2111, 2113, 2131, 2137, 2143, 2161, 2179, 2207, 2213, 2267, 2281, 2287, 2297, 2309, 2311, 2351, 2371, 2389, 2411, 2417, 2423, 2437, 2459, 2467, 2473, 2521, 2531, 2539, 2557, 2591, 2617, 2621, 2633, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2731, 2749, 2777, 2789, 2791, 2797, 2801, 2803, 2833, 2843, 2857, 2861, 2879, 2887, 2897, 2909, 2917, 2963, 2971, 2999, 3001, 3011, 3019, 3023, 3041, 3049, 3079, 3083, 3109, 3119, 3163, 3181, 3187, 3229, 3251, 3257, 3259, 3271, 3299, 3301, 3313, 3319, 3343, 3359, 3391, 3433, 3461, 3463, 3467, 3469, 3499, 3517, 3527, 3529, 3539, 3541, 3557, 3559, 3571, 3607, 3613] : List ℕ), q ∈ ([431, 463, 491, 521, 547, 563, 571, 601, 643, 691, 709, 733, 757, 761, 811, 829, 839, 863, 907, 953, 983, 1019, 1033, 1051, 1069, 1087, 1091, 1109, 1117, 1129, 1163, 1187, 1213, 1231, 1297, 1301, 1303, 1321, 1373, 1381, 1423, 1429, 1447, 1453, 1471, 1489, 1543, 1549, 1553, 1619, 1637, 1657, 1663, 1723, 1747, 1783, 1811, 1831, 1847, 1861, 1867, 1877, 1879, 1901, 1907, 1951, 1997, 1999, 2039, 2053, 2063, 2083, 2087, 2089, 2131, 2143, 2179, 2207, 2287, 2311, 2371, 2389, 2411, 2417, 2423, 2437, 2473, 2521, 2531, 2557, 2591, 2621, 2633, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2749, 2777, 2797, 2833, 2879, 2971, 2999, 3001, 3019, 3049, 3083, 3109, 3163, 3187, 3251, 3257, 3259, 3271, 3319, 3343, 3463, 3499, 3527, 3541, 3557, 3559, 3607] : List ℕ) ∨ q ∈ ([401, 409, 457, 487, 503, 593, 613, 619, 701, 739, 827, 857, 1031, 1061, 1063, 1123, 1217, 1259, 1291, 1433, 1459, 1583, 1597, 1607, 1693, 1697, 1709, 1741, 1753, 1777, 1787, 1801, 1873, 1913, 1931, 1993, 2003, 2011, 2111, 2113, 2137, 2161, 2213, 2267, 2281, 2297, 2309, 2351, 2459, 2467, 2539, 2617, 2657, 2731, 2789, 2791, 2801, 2803, 2843, 2857, 2861, 2887, 2897, 2909, 2917, 2963, 3011, 3023, 3041, 3079, 3119, 3181, 3229, 3299, 3301, 3313, 3359, 3391, 3433, 3461, 3467, 3469, 3517, 3529, 3539, 3571, 3613] : List ℕ) := by decide +kernel
  have hK : ∀ q, q.Prime → 401 ≤ q → q ≤ 3613 → q ∉ ([401, 409, 457, 487, 503, 593, 613, 619, 701, 739, 827, 857, 1031, 1061, 1063, 1123, 1217, 1259, 1291, 1433, 1459, 1583, 1597, 1607, 1693, 1697, 1709, 1741, 1753, 1777, 1787, 1801, 1873, 1913, 1931, 1993, 2003, 2011, 2111, 2113, 2137, 2161, 2213, 2267, 2281, 2297, 2309, 2351, 2459, 2467, 2539, 2617, 2657, 2731, 2789, 2791, 2801, 2803, 2843, 2857, 2861, 2887, 2897, 2909, 2917, 2963, 3011, 3023, 3041, 3079, 3119, 3181, 3229, 3299, 3301, 3313, 3359, 3391, 3433, 3461, 3467, 3469, 3517, 3529, 3539, 3571, 3613] : List ℕ) → ¬ q ∣ padicValNat 2 n := by
    intro q hq hlo' hX hR hqa
    by_cases hk : q ∈ ([431, 463, 491, 521, 547, 563, 571, 601, 643, 691, 709, 733, 757, 761, 811, 829, 839, 863, 907, 953, 983, 1019, 1033, 1051, 1069, 1087, 1091, 1109, 1117, 1129, 1163, 1187, 1213, 1231, 1297, 1301, 1303, 1321, 1373, 1381, 1423, 1429, 1447, 1453, 1471, 1489, 1543, 1549, 1553, 1619, 1637, 1657, 1663, 1723, 1747, 1783, 1811, 1831, 1847, 1861, 1867, 1877, 1879, 1901, 1907, 1951, 1997, 1999, 2039, 2053, 2063, 2083, 2087, 2089, 2131, 2143, 2179, 2207, 2287, 2311, 2371, 2389, 2411, 2417, 2423, 2437, 2473, 2521, 2531, 2557, 2591, 2621, 2633, 2659, 2663, 2671, 2677, 2683, 2687, 2713, 2729, 2749, 2777, 2797, 2833, 2879, 2971, 2999, 3001, 3019, 3049, 3083, 3109, 3163, 3187, 3251, 3257, 3259, 3271, 3319, 3343, 3463, 3499, 3527, 3541, 3557, 3559, 3607] : List ℕ)
    · exact gb_killS hP h3P E hodd q hk hqa
    · exact hl q hq hlo' hX (fun hs => (hSKR q hs).elim hk hR) hqa
  by_cases hy : ∃ q, q.Prime ∧ 401 ≤ q ∧ q ≤ 2267 ∧ q ∣ padicValNat 2 n
  · have := h1 n h hiff he hodd hlo h357 hb hdv hK hy hcard
    omega
  · obtain ⟨q, hq, h7, hX, hd⟩ := hx
    have hgt : 2267 < q := by
      by_contra hc
      exact hy ⟨q, hq, h7, by omega, hd⟩
    have := h2 n h hiff he hodd hlo h357 hb hdv hK
      (fun q hq h7 hX hd => hy ⟨q, hq, h7, hX, hd⟩) ⟨q, hq, hgt, hX, hd⟩ hcard
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-! Exponent 13 component-certificate engine and exact bound for odd multiples. -/

namespace ZFrontier
open Finset

theorem sum_excess_product_u2 (L : Finset ℕ) (w : ℕ → ℚ)
    (hw : ∀ q ∈ L, 1 ≤ w q) :
    (1 - ∑q ∈ L, (w q - 1)) * (∏q ∈ L,w q) ≤ 1 := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert q L hq ih =>
    have hq1 := hw q (Finset.mem_insert_self q L)
    have hL (j) (hj : j∈L) := hw j (Finset.mem_insert_of_mem hj)
    have hS : 0 ≤ ∑j∈L,(w j-1) := Finset.sum_nonneg (fun j hj => sub_nonneg.mpr (hL j hj))
    have hP : 0 ≤ ∏j∈L,w j := Finset.prod_nonneg (fun j hj => le_trans zero_le_one (hL j hj))
    have hD := mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1)
       (add_nonneg (sub_nonneg.mpr hq1) hS)) hP
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    nlinarith only [ih hL,hD]

theorem gap_of_prod_u2 {L : Finset ℕ} {w : ℕ → ℚ} {x : ℚ}
    (hw : ∀ q ∈ L, 1 ≤ w q) (hx : 0 ≤ x)
    (h : 1 ≤ x*(∏q∈L,w q)) : 1-x ≤ ∑q∈L,(w q-1) := by
  let S : ℚ := ∑q∈L,(w q-1)
  let Z : ℚ := ∏q∈L,w q
  change 1-x ≤ S
  by_cases big : 1 ≤ S
  · linarith
  have hs : 0≤1-S := by linarith
  have hz : (1-S)*Z≤1 := sum_excess_product_u2 L w hw
  have z : 1-S ≤ x := calc
    1-S = (1-S)*1 := (mul_one _).symm
    _ ≤ (1-S)*(x*Z) := mul_le_mul_of_nonneg_left h hs
    _ = x*((1-S)*Z) := by ring
    _ ≤ x*1 := mul_le_mul_of_nonneg_left hz hx
    _ = x := mul_one _
  linarith

theorem step_shape_u2 {y b : ℕ} {X : Finset ℕ}
    (px : ∀ x∈X, x.Prime) (n2 : 2∉X) (n3 : 3∉X) (even : 2∣y+1)
    (oddD : (y+1) / 2^((y+1).factorization 2) ∣ 3^b * ∏ x∈X,x) :
    ∃ k j : ℕ, 1≤k ∧ j≤b ∧
      y+1 = 2^k * 3^j * ∏ x∈X.filter (fun x => x∣y+1),x := by
  classical
  let k := (y+1).factorization 2
  let t := (y+1)/2^k
  have split : y+1 = 2^k*t := (Nat.ordProj_mul_ordCompl_eq_self (y+1) 2).symm
  have kp : 1≤k := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp even
  obtain ⟨d,e,hd,he,ht⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show t ∣ 3^b * ∏x∈X,x from oddD)
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  have eqy : y+1 = 2^k*3^j*e := by rw [split,ht,mul_assoc]
  have sq : Squarefree (∏x∈X,x) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne => ?_)
      (fun p hp => (px p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (px p hp) (px q hq)).mpr ne)
  have free : Squarefree e := sq.squarefree_of_dvd he
  have nx : (∏x∈X,x)≠0 := Finset.prod_ne_zero_iff.mpr (fun x hx => (px x hx).ne_zero)
  have sub := Nat.primeFactors_mono he nx
  rw [Nat.primeFactors_prod px] at sub
  have filt : X.filter (fun x => x∣y+1) = e.primeFactors := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,dy⟩ := mem_filter.mp hx
      have c2 := (Nat.coprime_primes (px x hx) Nat.prime_two).mpr (fun h => n2 (h ▸ hx))
      have c3 := (Nat.coprime_primes (px x hx) Nat.prime_three).mpr (fun h => n3 (h ▸ hx))
      rw [eqy] at dy
      exact Nat.mem_primeFactors.mpr ⟨px x hx,
        ((c2.pow_right k).mul_right (c3.pow_right j)).dvd_of_dvd_mul_left dy,free.ne_zero⟩
    · intro hx
      refine mem_filter.mpr ⟨sub hx,?_⟩
      rw [eqy]
      exact (Nat.dvd_of_mem_primeFactors hx).trans (dvd_mul_left _ _)
  refine ⟨k,j,kp,hj,?_⟩
  rw [filt,Nat.prod_primeFactors_of_squarefree free]
  exact eqy

end ZFrontier

namespace ZFrontier
open Finset

def oddShift_u2 (y : ℕ) := (y+1)/2^((y+1).factorization 2)

theorem least_has_no_child_u2 {P : Finset ℕ} {y : ℕ} (pr : ∀q∈P,q.Prime ∧ 3<q)
    (hy : y∈P) (least : ∀q∈P,y≤q) : ∀q∈P,¬q∣y+1 := by
  intro q hq d
  have y2 : y≠2 := by have := (pr y hy).2; omega
  have q2 : q≠2 := by have := (pr q hq).2; omega
  have t := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
    (pr q hq).1 q2 (pr y hy).1 y2 d
  have := least q hq
  have := (pr q hq).2
  omega

end ZFrontier

namespace ZFrontier
open Finset

set_option maxHeartbeats 1200000 in
private theorem sum_fourfold_u2 (f : ℕ → ℚ) : ∀ (n : ℕ) (T : Finset ℕ) (x : ℚ),
    T.card=n → 0<x → (∀q∈T,x≤f q) →
    (∀q∈T,∀r∈T,q<r → 4*f q≤f r) →
    (∑q∈T, 2/f q) ≤ 8/(3*x) := by
  classical
  intro n
  induction n with
  | zero =>
    intro T x card hx _ _
    rw [Finset.card_eq_zero.mp card, Finset.sum_empty]
    positivity
  | succ n ih =>
    intro T x card hx lo step
    have ne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q,hq,small⟩ : ∃q∈T,∀r∈T,q≤r :=
      ⟨T.min' ne, Finset.min'_mem T ne, fun r hr => Finset.min'_le T r hr⟩
    have fq : 0<f q := hx.trans_le (lo q hq)
    have rest := ih (T.erase q) (4*f q)
      (by rw [Finset.card_erase_of_mem hq, card]; rfl) (by positivity)
      (fun r hr => step q hq r (Finset.mem_of_mem_erase hr)
        (lt_of_le_of_ne (small r (Finset.mem_of_mem_erase hr))
          (Finset.ne_of_mem_erase hr).symm))
      (fun y hy z hz => step y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz))
    rw [← Finset.add_sum_erase T _ hq]
    calc
      2/f q + (∑r∈T.erase q,2/f r) ≤ 2/f q+8/(3*(4*f q)) := add_le_add_right rest _
      _ = 8/(3*f q) := by field_simp [ne_of_gt fq] <;> ring
      _ ≤ 8/(3*x) := by
        rw [div_le_div_iff₀ (by positivity : 0<3*f q) (by positivity : 0<3*x)]
        linarith [lo q hq]

theorem mersenne_excess_sum_u2 {M : Finset ℕ} {e : ℕ} (he : 2≤e)
    (hm : ∀ p∈M, ∃ k:ℕ, e≤k ∧ k%2=1 ∧ p+1=2^k) :
    (∑p∈M, 2/((p:ℚ)-1)) ≤ 8/(3*((2:ℚ)^e-2)) := by
  have cap : 4≤(2:ℕ)^e := Nat.pow_le_pow_right (by decide : 0<2) he
  have cap' : (4:ℚ)≤(2:ℚ)^e := by exact_mod_cast cap
  refine sum_fourfold_u2 (fun p:ℕ => (p:ℚ)-1) M.card M ((2:ℚ)^e-2) rfl (by linarith) ?_ ?_
  · intro p hp
    obtain ⟨k,hk,_,eq⟩ := hm p hp
    have h : (2:ℕ)^e≤p+1 := by rw [eq]; exact Nat.pow_le_pow_right (by decide : 0<2) hk
    have h' : (2:ℚ)^e≤(p:ℚ)+1 := by exact_mod_cast h
    linarith
  · intro p hp r hr pr
    obtain ⟨k,_,hk,eq⟩ := hm p hp
    obtain ⟨j,_,hj,er⟩ := hm r hr
    have lt : k<j := by
      by_contra! kj
      have zz := Nat.pow_le_pow_right (by decide : 0<2) kj
      omega
    have kj : k+2≤j := by omega
    have jump : (4:ℕ)*(p+1)≤r+1 := calc
      4*(p+1) = (2:ℕ)^(k+2) := by rw [eq,pow_add]; ring
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide : 0<2) kj
      _ = r+1 := er.symm
    have z : (4:ℚ)*((p:ℚ)+1)≤(r:ℚ)+1 := by exact_mod_cast jump
    linarith

end ZFrontier

namespace ZFrontier
open Finset

/-- Any nonnegative set of endpoint prices and a price per unit of 3-adic
    valuation give an upper bound on the combined weight of the leaves. -/
theorem price_bound_u2 {S X : Finset ℕ} {c : ℕ} {rate : ℚ}
    {charge : ℕ → ℕ} {uses : ℕ → Finset ℕ} {weight price : ℕ → ℚ}
    (rate0 : 0≤rate) (price0 : ∀f∈X,0≤price f)
    (within : ∀y∈S,uses y⊆X)
    (unique : ∀f∈X,∀y∈S,∀z∈S,f∈uses y → f∈uses z → y=z)
    (total : (∑y∈S,charge y) ≤ c)
    (localBound : ∀y∈S,weight y ≤ (charge y:ℚ)*rate+∑f∈uses y,price f) :
    (∑y∈S,weight y) ≤ (c:ℚ)*rate+∑f∈X,price f := by
  classical
  have rows (y) (hy:y∈S) : (∑f∈uses y,price f) =
      ∑f∈X,if f∈uses y then price f else 0 := by
    rw [←Finset.sum_filter]
    congr 1
    ext f
    simp only [mem_filter]
    exact ⟨fun h => ⟨within y hy h,h⟩,fun h => h.2⟩
  have cols (f) (hf:f∈X) : (∑y∈S,if f∈uses y then price f else 0) ≤ price f := by
    rw [←Finset.sum_filter]
    have card : (S.filter (fun y => f∈uses y)).card ≤ 1 :=
      Finset.card_le_one.mpr (fun y hy z hz =>
        unique f hf y (mem_filter.mp hy).1 z (mem_filter.mp hz).1
          (mem_filter.mp hy).2 (mem_filter.mp hz).2)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast card) (price0 f hf)).trans_eq (one_mul _)
  have endpoints : (∑y∈S,∑f∈uses y,price f) ≤ ∑f∈X,price f := by
    simp_rw [Finset.sum_congr rfl rows, Finset.sum_comm (s:=S) (t:=X)]
    exact Finset.sum_le_sum cols
  have numeric : (∑y∈S,(charge y:ℚ)) ≤ (c:ℚ) := by exact_mod_cast total
  calc
    (∑y∈S,weight y) ≤ ∑y∈S,((charge y:ℚ)*rate+∑f∈uses y,price f) :=
      Finset.sum_le_sum localBound
    _ ≤ (c:ℚ)*rate+∑f∈X,price f := by
      rw [Finset.sum_add_distrib,←Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right numeric rate0) endpoints

end ZFrontier

namespace ZFrontier
open Finset

/-- The integer divisibility budget supplies the two packing constraints:
    total 3-adic charge and disjoint endpoint masks. -/
theorem allocation_u2 {S X : Finset ℕ} {c : ℕ} {u : ℕ → ℕ}
    (nonzero : ∀q∈S,u q≠0)
    (prime : ∀f∈X,f.Prime) (no3 : 3∉X)
    (mass : (∏q∈S,u q) ∣ 3^c*(∏f∈X,f)) :
    (∑q∈S,(u q).factorization 3) ≤ c ∧
    ∀f∈X,∀q∈S,∀r∈S,f∣u q → f∣u r → q=r := by
  classical
  have xNZ : (∏f∈X,f) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun f hf => (prime f hf).ne_zero)
  have uNZ : (∏q∈S,u q) ≠ 0 := Finset.prod_ne_zero_iff.mpr nonzero
  have cNZ : (3:ℕ)^c ≠ 0 := by positivity
  have bounded := (Nat.factorization_le_iff_dvd uNZ (Nat.mul_ne_zero cNZ xNZ)).mpr mass
  have cop3 : ¬3∣∏f∈X,f := by
    intro d
    obtain ⟨f,hf,df⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp d
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime f hf)).mp df
    exact no3 (eq ▸ hf)
  constructor
  · have b := bounded 3
    rw [Nat.factorization_prod_apply nonzero,Nat.factorization_mul cNZ xNZ,
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd cop3] at b
    simpa [Nat.factorization_pow, Nat.prime_three.factorization_self] using b
  · have sq : Squarefree (∏f∈X,f) := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne => ?_)
        (fun p hp => (prime p hp).squarefree)
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (prime p hp) (prime q hq)).mpr ne)
    intro f hf q hq r hr dq dr
    by_contra diff
    have sub : ({q,r}:Finset ℕ)⊆S := by simp [insert_subset_iff,hq,hr]
    have both : f*f ∣ ∏y∈S,u y := by
      have d := Finset.prod_dvd_prod_of_subset _ _ u sub
      rw [Finset.prod_pair diff] at d
      exact (Nat.mul_dvd_mul dq dr).trans d
    have c3 := ((Nat.coprime_primes (prime f hf) Nat.prime_three).mpr (fun e=>no3 (e ▸ hf))).pow_right c
    have repeatD := (c3.mul_left c3).dvd_of_dvd_mul_left (both.trans mass)
    exact (Nat.squarefree_iff_prime_squarefree.mp sq f (prime f hf)) repeatD

end ZFrontier

namespace ZSearch
def powMod_u2 (b e m : Nat) : Nat :=
  if e = 0 then 1%m else
    let h := powMod_u2 b (e/2) m
    let t := (h*h)%m
    if e%2 == 1 then (t*b)%m else t
termination_by e

def possiblePrime_u2 (p : Nat) : Bool := Id.run do
  if p ≤ 1 then return false
  for t in [2,3,5,7,11,13,17,19,23,29,31] do
    if p%t == 0 then return p == t
  return [2,3,5,7,11].all (fun t => powMod_u2 t p p == t%p)


theorem powMod_correct_u2 (b e m : ℕ) : powMod_u2 b e m = b^e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powMod_u2]
    split
    · rename_i h
      simp [h]
    · rename_i ne
      have small : e/2<e := by omega
      rw [ih _ small]
      by_cases parity : e%2=1
      · simp only [parity,beq_self_eq_true,ite_true]
        have ex : e = e/2+e/2+1 := by omega
        conv_rhs => rw [ex,pow_succ,pow_add]
        simp only [Nat.mul_mod_mod,Nat.mod_mul_mod]
      · have ex : e=e/2+e/2 := by omega
        have eq : (e%2==1)=false := by simpa using parity
        simp only [eq,Bool.false_eq_true,ite_false]
        conv_rhs => rw [ex,pow_add]
        simp only [Nat.mul_mod_mod,Nat.mod_mul_mod]

theorem fermat_necessary_u2 {p : ℕ} (hp : p.Prime) (b : ℕ) :
    powMod_u2 b p p = b % p := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [powMod_correct_u2]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact ZMod.pow_card _

set_option maxHeartbeats 1000000 in
theorem prime_passes_u2 {p : ℕ} (hp : p.Prime) : possiblePrime_u2 p = true := by
  have big : ¬p≤1 := by have := hp.two_le; omega
  have test (b : ℕ) : (powMod_u2 b p p == b%p)=true := by simp [fermat_necessary_u2 hp]
  have trial (t : ℕ) (ht:t.Prime) (d : p%t=0) : (p==t)=true := by
    have h := (Nat.prime_dvd_prime_iff_eq ht hp).mp (Nat.dvd_of_mod_eq_zero d)
    simp [h]
  by_cases tiny : p≤31
  · interval_cases p <;> first | decide +kernel | norm_num at hp
  have nd (t : ℕ) (ht : t.Prime) (lt : t≤31) : p%t≠0 := by
    intro dv
    have e := (Nat.prime_dvd_prime_iff_eq ht hp).mp (Nat.dvd_of_mod_eq_zero dv)
    omega
  have v2 := nd 2 (by norm_num) (by decide)
  have v3 := nd 3 (by norm_num) (by decide)
  have v5 := nd 5 (by norm_num) (by decide)
  have v7 := nd 7 (by norm_num) (by decide)
  have v11 := nd 11 (by norm_num) (by decide)
  have v13 := nd 13 (by norm_num) (by decide)
  have v17 := nd 17 (by norm_num) (by decide)
  have v19 := nd 19 (by norm_num) (by decide)
  have v23 := nd 23 (by norm_num) (by decide)
  have v29 := nd 29 (by norm_num) (by decide)
  have v31 := nd 31 (by norm_num) (by decide)
  simp [possiblePrime_u2,big,List.forIn_cons,List.forIn_nil,test,v2,v3,v5,v7,v11,v13,v17,v19,v23,v29,v31]

end ZSearch

namespace ZFrontier
open Finset

/-- A non-Mersenne terminal spends either a unit of 3 or an endpoint. -/
theorem terminal_spends_u2 {y c : ℕ} {X : Finset ℕ}
    (px : ∀f∈X,f.Prime) (nonM : ¬∃ k : ℕ,y+1=2^k)
    (ledger : oddShift_u2 y ∣ 3^c*(∏f∈X,f)) :
    1≤(oddShift_u2 y).factorization 3 ∨ ∃f∈X,f∣oddShift_u2 y := by
  have nz : oddShift_u2 y≠0 := fun eq => (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero y))
    (by change 2∣oddShift_u2 y; rw [eq]; exact dvd_zero _)
  have ne : oddShift_u2 y≠1 := by
    intro eq
    apply nonM
    refine ⟨(y+1).factorization 2,?_⟩
    have h := Nat.ordProj_mul_ordCompl_eq_self (y+1) 2
    change 2^((y+1).factorization 2)*oddShift_u2 y = y+1 at h
    simpa [eq] using h.symm
  let f := (oddShift_u2 y).minFac
  have pf := Nat.minFac_prime ne
  have fd : f∣oddShift_u2 y := Nat.minFac_dvd _
  rcases pf.dvd_mul.mp (fd.trans ledger) with d|d
  · have eq : f=3 := (Nat.prime_dvd_prime_iff_eq pf Nat.prime_three).mp (pf.dvd_of_dvd_pow d)
    exact Or.inl (Nat.prime_three.factorization_pos_of_dvd nz (eq ▸ fd))
  · obtain ⟨g,hg,dg⟩ := (pf.prime.dvd_finsetProd_iff _).mp d
    have eq : f=g := (Nat.prime_dvd_prime_iff_eq pf (px g hg)).mp dg
    exact Or.inr ⟨f,eq ▸ hg,fd⟩

end ZFrontier

/-! The initial balance: strip the primes forced by 1 + 3^13. -/
namespace ZComponents
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

set_option maxHeartbeats 2000000 in
theorem stripped_u2 {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (ex:n.factorization 3=13) :
    let a:=padicValNat 2 n
    ∃P : Finset ℕ,(∀p∈P,p.Prime ∧ 3<p ∧ p∉({5,7,13,17,19,103,617,398581}:Finset ℕ)) ∧
      (2^a+1)*32768*(∏p∈P,(p+1))=2^(a+1)*19683*(∏p∈P,p) := by
  classical
  dsimp only
  rw [←Nat.factorization_def n Nat.prime_two]
  let a:=n.factorization 2
  have nn := perfect.2.ne'
  have simple : ∀r∈n.primeFactors,r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr r2 r3
    have p := Nat.prime_of_mem_primeFactors hr
    have positive := p.factorization_pos_of_dvd nn (Nat.dvd_of_mem_primeFactors hr)
    have less : ¬2≤n.factorization r := fun g => r3 ((kernel r).mp
      ⟨p,r2,(p.pow_dvd_iff_le_factorization nn).mpr g⟩)
    omega
  have h3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    Nat.dvd_of_factorization_pos (p:=3) (n:=n) (by omega),nn⟩
  let Q := (n.primeFactors.erase 2).filter (fun r => ¬r∈({3}:Finset ℕ))
  obtain ⟨hp,E⟩ := kernel_balance_one perfect h3 (by decide) simple
  rw [ex] at E
  change (2^a+1)*(1+3^13)*(∏p∈Q,(p+1))=2^(a+1)*3^13*∏p∈Q,p at E
  have F := facts hp (prime_dvd_three_pow (e:=13)) E
  have down {p q : ℕ} (pP:p∈Q) (pq:q.Prime) (n2:q≠2) (n3:q≠3) (d:q∣p+1) : q∈Q :=
    F.1 q pq n2 (by simpa using n3) p pP d
  have p398581 : 398581∈Q := F.2.2.2.2.2.2.1 398581 (by norm_num) (by decide) (by decide) (by decide)
  have p17 := down (q:=17) p398581 (by norm_num) (by decide) (by decide) (by decide)
  have p19 := down (q:=19) p398581 (by norm_num) (by decide) (by decide) (by decide)
  have p617 := down (q:=617) p398581 (by norm_num) (by decide) (by decide) (by decide)
  have p5 := down (q:=5) p19 (by norm_num) (by decide) (by decide) (by decide)
  have p103 := down (q:=103) p617 (by norm_num) (by decide) (by decide) (by decide)
  have p13 := down (q:=13) p103 (by norm_num) (by decide) (by decide) (by decide)
  have p7 := down (q:=7) p13 (by norm_num) (by decide) (by decide) (by decide)
  let I : Finset ℕ := {5,7,13,17,19,103,617,398581}
  let P := Q \ I
  have sub : I ⊆ Q := by simp [I,insert_subset_iff,p398581,p17,p19,p617,p5,p103,p13,p7]
  have balance : (2^a+1)*32768*(∏q∈P,(q+1)) = 2^(a+1)*19683*∏q∈P,q := by
    rw [←prod_sdiff (f:=fun p : ℕ => p+1) sub,←prod_sdiff (f:=fun p : ℕ => p) sub] at E
    change (2^a+1)*(1+3^13)*((∏q∈P,(q+1))*(∏q∈I,(q+1))) =
      2^(a+1)*3^13*((∏q∈P,q)*(∏q∈I,q)) at E
    have va : (∏q∈I,(q+1))=6197424864583680 := by decide +kernel
    have vb : (∏q∈I,q)=3722655948517415 := by decide +kernel
    rw [va,vb] at E
    apply Nat.eq_of_mul_eq_mul_left (n:=301535131829910615) (by decide)
    linear_combination E
  refine ⟨P,?_,balance⟩
  intro p h
  obtain ⟨hQ,hI⟩ := mem_sdiff.mp h
  have pr := hp p hQ
  have pg := pr.1.two_le
  have p3 : p≠3 := by simpa using (mem_filter.mp hQ).2
  exact ⟨pr.1,by omega,hI⟩

end ZComponents

/-! Partition the prime successors according to two factors of the external source. -/
namespace ZComponents
open Finset

theorem partition_source_u2 (P : Finset ℕ) (F G M : ℕ)
    (pr : ∀p∈P,p.Prime ∧ 3<p)
    (eq : F*G*(∏p∈P,(p+1))=M*(∏p∈P,p)) :
    ∃ L R : Finset ℕ, Disjoint L R ∧ L∪R=P ∧ ∃ C D : ℕ, C*D=M ∧
      F*(∏p∈L,(p+1))=C*(∏p∈L,p) ∧ G*(∏p∈R,(p+1))=D*(∏p∈R,p) := by
  classical
  induction P using Finset.strongInduction generalizing F G with
  | H P ih =>
    by_cases ne : P.Nonempty
    · let p := P.max' ne
      have pm : p∈P := P.max'_mem _
      have prime := (pr p pm).1
      have positive := prime.pos
      have last (q) (hq:q∈P) := P.le_max' q hq
      have ndiv (q) (hq:q∈P) : ¬p∣q+1 := by
        intro d
        have le := Nat.le_of_dvd (Nat.succ_pos q) d
        have lq := last q hq
        by_cases same : p=q
        · subst q
          have un := (Nat.dvd_add_right (dvd_refl p)).mp d
          exact prime.not_dvd_one un
        · have qp : q+1=p := by omega
          have po := prime.odd_of_ne_two (by have := (pr p pm).2; omega)
          have qo := (pr q hq).1.odd_of_ne_two (by have := (pr q hq).2; omega)
          obtain ⟨_,py⟩ := po
          obtain ⟨_,qy⟩ := qo
          omega
      have rhs : p∣M*(∏q∈P,q) := (dvd_prod_of_mem (fun q : ℕ=>q) pm).trans (dvd_mul_left _ _)
      rw [←eq] at rhs
      have fg : p∣F ∨ p∣G := by
        rcases prime.dvd_mul.mp rhs with h|h
        · exact prime.dvd_mul.mp h
        · obtain ⟨q,hq,d⟩ := (prime.prime.dvd_finsetProd_iff _).mp h
          exact (ndiv q hq d).elim
      let T := P.erase p
      have smaller : T ⊂ P := erase_ssubset pm
      have sub (q) (hq:q∈T) := pr q (mem_of_mem_erase hq)
      rw [←mul_prod_erase P (fun q:ℕ=>q+1) pm,←mul_prod_erase P (fun q:ℕ=>q) pm] at eq
      rcases fg with ⟨f,hf⟩|⟨g,hg⟩
      · have next : (f*(p+1))*G*(∏q∈T,(q+1))=M*(∏q∈T,q) := by
          apply Nat.eq_of_mul_eq_mul_left positive
          dsimp [T]
          rw [hf] at eq
          linear_combination eq
        obtain ⟨L,R,dis,un,C,D,cd,left,right⟩ := ih T smaller (f*(p+1)) G sub next
        have outside : p∉L∪R := by rw [un]; exact notMem_erase _ _
        have l : p∉L := fun h=>outside (mem_union_left _ h)
        have r : p∉R := fun h=>outside (mem_union_right _ h)
        refine ⟨insert p L,R,Finset.disjoint_insert_left.mpr ⟨r,dis⟩,?_,C,D,cd,?_,right⟩
        · rw [insert_union,un,insert_erase pm]
        · rw [prod_insert l,prod_insert l,hf]
          linear_combination p*left
      · have next : F*(g*(p+1))*(∏q∈T,(q+1))=M*(∏q∈T,q) := by
          apply Nat.eq_of_mul_eq_mul_left positive
          dsimp [T]
          rw [hg] at eq
          linear_combination eq
        obtain ⟨L,R,dis,un,C,D,cd,left,right⟩ := ih T smaller F (g*(p+1)) sub next
        have outside : p∉L∪R := by rw [un]; exact notMem_erase _ _
        have l : p∉L := fun h=>outside (mem_union_left _ h)
        have r : p∉R := fun h=>outside (mem_union_right _ h)
        refine ⟨L,insert p R,Finset.disjoint_insert_right.mpr ⟨l,dis⟩,?_,C,D,cd,left,?_⟩
        · rw [union_insert,un,insert_erase pm]
        · rw [prod_insert r,prod_insert r,hg]
          linear_combination p*right
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      subst P
      exact ⟨∅,∅,by simp,by simp,F,G,by simpa using eq,by simp,by simp⟩

end ZComponents

/-! Charge and successor bounds for a component of an arbitrary external source. -/
namespace ZComponents
open Finset ZFrontier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem comp_budget_u2 {F m c D : ℕ} {P X T : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q)
    (E : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (sub : T⊆P) (term : ∀y∈T,∀q∈P,¬q∣y+1) : (∏y∈T,oddShift_u2 y)∣3^c*(∏f∈X,f) := by
  let v := ∏y∈T,oddShift_u2 y
  have divshift (y : ℕ) : oddShift_u2 y ∣ y+1 := Nat.ordCompl_dvd _ _
  have h : v ∣ ∏q∈P,(q+1) :=
    (Finset.prod_dvd_prod_of_dvd oddShift_u2 (fun q => q+1) (fun i _ => divshift i)).trans
      (Finset.prod_dvd_prod_of_subset _ _ (fun q => q+1) sub)
  have d := h.trans (dvd_mul_left (∏q∈P,(q+1)) (F*D))
  rw [E] at d
  have cop2 : v.Coprime 2 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro y _
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero y))).symm
  have copq (q) (hq:q∈P) : v.Coprime q := by
    apply Nat.coprime_prod_left_iff.mpr
    intro y hy
    exact (((pr q hq).1.coprime_iff_not_dvd).mpr
      (fun d=>term y hy q hq (d.trans (divshift y)))).symm
  exact (cop2.pow_right m).dvd_of_dvd_mul_left ((Nat.coprime_prod_right_iff.mpr copq).dvd_of_dvd_mul_right d)

theorem component_step_u2 {F m c D p k j : ℕ} {P X U : Finset ℕ}
    (hp : p∈P) (newp : p∉X) (sub : U⊆X) (budget : j≤c)
    (pos : ∀q∈X,0<q) (shape_u2 : p+1=2^k*3^j*(∏q∈U,q))
    (E : F*D*(∏q∈P,(q+1)) = 2^m*(3^c*(∏f∈X,f))*(∏q∈P,q)) :
    let X' := insert p (X \ U)
    F*(D*2^k)*(∏q∈P.erase p,(q+1)) =
      2^m*(3^(c-j)*(∏f∈X',f))*(∏q∈P.erase p,q) := by
  classical
  intro X'
  have fresh : p∉X \ U := fun h => newp (Finset.mem_sdiff.mp h).1
  have prodX : (∏f∈X',f)=p*∏f∈X \ U,f := Finset.prod_insert fresh
  have expo : 3^c = 3^j*3^(c-j) := by
    rw [←pow_add]; congr 1; omega
  rw [←Finset.mul_prod_erase P (fun q=>q+1) hp,←Finset.mul_prod_erase P (fun q=>q) hp,
      shape_u2,expo,←Finset.prod_sdiff (f:=fun q=>q) sub] at E
  have denpos : 0 < 3^j * (∏q∈U,q) := Nat.mul_pos (by positivity)
    (Finset.prod_pos (fun q h => pos q (sub h)))
  rw [prodX]
  apply Nat.eq_of_mul_eq_mul_left denpos
  linear_combination E

theorem component_coordinates_u2 {F m c D y H : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (balance : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (hy : y∈P) (terminal : ∀q∈P,¬q∣y+1) (small : y≤H) :
    let j := (oddShift_u2 y).factorization 3
    let U := X.filter (fun f=>f∣oddShift_u2 y)
    ∃ k : ℕ,1≤k ∧ k≤(H+1).log2 ∧ j≤c ∧ U∈X.powerset ∧
      y+1=2^k*3^j*(∏f∈U,f) := by
  classical
  dsimp only
  have sub : ({y}:Finset ℕ)⊆P := singleton_subset_iff.mpr hy
  have mass := comp_budget_u2 pr balance sub (fun q hq => (mem_singleton.mp hq) ▸ terminal)
  have rd : oddShift_u2 y ∣ 3^c*(∏f∈X,f) := by simpa using mass
  have op := (pr y hy).1.odd_of_ne_two (by have := (pr y hy).2; omega)
  have even : 2∣y+1 := by obtain ⟨t,ht⟩ := op; omega
  obtain ⟨k,j,kpos,jbound,shape_u2⟩ := step_shape_u2 px x2 x3 even rd
  let U := X.filter (fun f=>f∣y+1)
  have form : y+1=2^k*(3^j*(∏f∈U,f)) := by simpa [U,mul_assoc] using shape_u2
  have noPower (t) (ht:t.Prime) (missing:t∉X) : ¬t∣∏f∈U,f := by
    intro d
    obtain ⟨f,hf,df⟩ := (ht.prime.dvd_finsetProd_iff _).mp d
    have fx := (mem_filter.mp hf).1
    exact missing (((Nat.prime_dvd_prime_iff_eq ht (px f fx)).mp df) ▸ fx)
  have odd : ¬2∣3^j*(∏f∈U,f) := fun d => (Nat.prime_two.dvd_mul.mp d).elim
    (fun h => (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow h)) (noPower 2 Nat.prime_two x2)
  have om : oddShift_u2 y = 3^j*(∏f∈U,f) := by
    unfold oddShift_u2
    rw [form]
    exact Nat.ordCompl_pow_mul_of_not_dvd k Nat.prime_two odd
  have unz : (∏f∈U,f)≠0 := prod_ne_zero_iff.mpr (fun f hf => (px f (mem_filter.mp hf).1).ne_zero)
  have jm : (oddShift_u2 y).factorization 3=j := by
    rw [om,Nat.factorization_mul (by positivity) unz,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (noPower 3 Nat.prime_three x3)]
    simp [Nat.factorization_pow,Nat.prime_three.factorization_self]
  have um : X.filter (fun f=>f∣oddShift_u2 y) = U := by
    ext f
    simp only [U,mem_filter]
    constructor
    · rintro ⟨fx,fd⟩
      exact ⟨fx,fd.trans (Nat.ordCompl_dvd _ _)⟩
    · rintro ⟨fx,fd⟩
      have cp : f.Coprime 2 := (Nat.coprime_primes (px f fx) Nat.prime_two).mpr (fun e=>x2 (e ▸ fx))
      rw [form] at fd
      exact ⟨fx,om ▸ (cp.pow_right k).dvd_of_dvd_mul_left fd⟩
  have posR : 0<3^j*(∏f∈U,f) := Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero unz)
  have l : 2^k≤H+1 := (Nat.le_mul_of_pos_right _ posR).trans (form ▸ (by omega : y+1≤H+1))
  rw [jm,um]
  exact ⟨k,kpos,(Nat.le_log2 (by omega)).mpr l,jbound,mem_powerset.mpr (filter_subset _ _),
    by simpa [mul_assoc] using form⟩

theorem component_price_u2 {F m c D lo H y : ℕ} {P X : Finset ℕ}
    {rate cut : ℚ} {price : ℕ→ℚ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (balance : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (cut0 : 0≤cut) (cr : cut≤rate) (cp : ∀f∈X,cut≤price f)
    (tail : ∀q:ℕ,H<q → 2/((q:ℚ)-1)≤cut)
    (finite : ∀ k : Fin ((H+1).log2+1),∀j : Fin (c+1),∀U∈X.powerset,
      let q := 2^(k:ℕ)*3^(j:ℕ)*(∏f∈U,f)-1
      1≤(k:ℕ) → lo≤q → q≤H → q.Prime → (j:ℕ)≠0 ∨ U.Nonempty →
        2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate + ∑f∈U,price f)
    (hy : y∈P) (terminal : ∀q∈P,¬q∣y+1)
    (nonM : ¬∃k:ℕ,y+1=2^k) (floorY : lo≤y) :
    2/((y:ℚ)-1) ≤ ((oddShift_u2 y).factorization 3:ℚ)*rate +
      ∑f∈X.filter (fun f=>f∣oddShift_u2 y),price f := by
  classical
  let U := X.filter (fun f=>f∣oddShift_u2 y)
  let j := (oddShift_u2 y).factorization 3
  have st : ({y}:Finset ℕ)⊆P := singleton_subset_iff.mpr hy
  have ledger := comp_budget_u2 pr balance st (fun q hq => (mem_singleton.mp hq) ▸ terminal)
  have used := terminal_spends_u2 px nonM (by simpa using ledger)
  by_cases small : y≤H
  · obtain ⟨k,kg,kH,jc,us,sh⟩ := component_coordinates_u2 pr px x2 x3 balance hy terminal small
    have z : 2^k*3^j*(∏f∈U,f)-1=y := by change y+1=2^k*3^j*(∏f∈U,f) at sh; omega
    have check := finite ⟨k,by omega⟩ ⟨j,Nat.lt_succ_of_le jc⟩ U us
    dsimp only at check
    rw [z] at check
    apply check kg floorY small (pr y hy).1
    rcases used with h|⟨f,hf,d⟩
    · exact Or.inl (Nat.ne_of_gt h)
    · exact Or.inr ⟨f,mem_filter.mpr ⟨hf,d⟩⟩
  · have r0 := cut0.trans cr
    have prices (f) (hf:f∈U) : 0≤price f := cut0.trans (cp f (mem_filter.mp hf).1)
    have sum0 : 0≤∑f∈U,price f := sum_nonneg prices
    apply (tail y (by omega)).trans
    rcases used with h|⟨f,hf,df⟩
    · have hj : (1:ℚ)≤(j:ℚ) := by exact_mod_cast h
      have large := mul_le_mul_of_nonneg_right hj r0
      change cut ≤ (j:ℚ)*rate+∑f∈U,price f
      linarith
    · have hfU : f∈U := mem_filter.mpr ⟨hf,df⟩
      have large := Finset.single_le_sum prices hfU
      have jpos : 0≤(j:ℚ)*rate := mul_nonneg (by positivity) r0
      change cut ≤ (j:ℚ)*rate+∑f∈U,price f
      linarith [cp f hf]

theorem component_gap_u2 {F m D c : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime)
    (apart : ∀q∈P,q∉X)
    (E : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (closeF : (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m)
    (below : (D:ℚ)/(3^c*(∏f∈X,f):ℕ) ≤ 1) :
    ∃ L : Finset ℕ, L⊆P ∧ (∀q∈L,∀r∈P,¬r∣q+1) ∧
      1-(D:ℚ)/(3^c*(∏f∈X,f):ℕ)-2/(2:ℚ)^100 ≤ ∑q∈L,2/((q:ℚ)-1) := by
  let K := 3^c*(∏f∈X,f)
  let N := insert 2 (insert 3 X)
  have kn : 0<K := Nat.mul_pos (by positivity) (prod_pos fun f hf=>(px f hf).pos)
  have kq : (0:ℚ)<K := by exact_mod_cast kn
  have pw : (0:ℚ)<(2:ℚ)^m := by positivity
  have pp (q) (hq:q∈P) : q.Prime ∧ q≠2 := ⟨(pr q hq).1,by have := (pr q hq).2; omega⟩
  have kpr (p : ℕ) (hp:p.Prime) (dvd:p∣2^m*K) : p∈N := by
    rcases hp.dvd_mul.mp dvd with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow d)))
    apply mem_insert_of_mem
    rcases hp.dvd_mul.mp d with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow d)))
    · obtain ⟨f,hf,df⟩ := (hp.prime.dvd_finsetProd_iff _).mp d
      exact mem_insert_of_mem (((Nat.prime_dvd_prime_iff_eq hp (px f hf)).mp df) ▸ hf)
  have doubling : (2^0+1)*(F*D)*(∏q∈P,(q+1))=2^(0+1)*(2^m*K)*(∏q∈P,q) := by
    change F*D*(∏q∈P,(q+1))=2^m*K*(∏q∈P,q) at E
    simpa [mul_assoc] using congrArg (fun t : ℕ=>2*t) E
  let weight := fun q:ℕ=>((q:ℚ)+1)/((q:ℚ)-1)
  obtain ⟨L,lp,leaf,lower⟩ := master_gen (m:=0) pp kpr (Nat.mul_pos (by positivity) kn) doubling weight
    (fun q hq=>⟨one_add_le_B (pr q hq).1.two_le, le_rfl⟩) (fun _ _ _ _ _ _ bad=> (bad rfl).elim)
  refine ⟨L,lp,?_,?_⟩
  · intro q hq r hr d
    have rh := leaf q hq r (pp r hr).1 (pp r hr).2 d
    rcases mem_insert.mp rh with e|h
    · exact (pp r hr).2 e
    · rcases mem_insert.mp h with e|h
      · have := (pr r hr).2; omega
      · exact apart r hr h
  have hw q (hq:q∈L) : 1 ≤ weight q := by
    have v := one_add_le_B (pr q (lp hq)).1.two_le
    dsimp [weight]; linarith [show 0≤1/(q:ℚ) by positivity]
  let x := ((F:ℚ)*D)/((2:ℚ)^m*K)
  have xx : 0≤x := by dsimp [x]; positivity
  have chain : 1 ≤ x*(∏q∈L,weight q) := by
    push_cast at lower
    norm_num at lower
    dsimp [x]; linarith only [lower]
  have sumB := gap_of_prod_u2 hw xx chain
  have rate : x ≤ (D:ℚ)/K+2/(2:ℚ)^100 := by
    change (D:ℚ)/K ≤ 1 at below
    have err := mul_le_mul_of_nonneg_left below (by norm_num : 0≤2/(2:ℚ)^100)
    have fbound := (div_le_iff₀ pw).mpr closeF
    calc x = ((F:ℚ)/(2:ℚ)^m)*((D:ℚ)/K) := by dsimp [x]; ring
         _ ≤ (1+2/(2:ℚ)^100)*((D:ℚ)/K) := mul_le_mul_of_nonneg_right fbound (by positivity)
         _ ≤ _ := by linarith only [err]
  have sumEq : (∑q∈L,(weight q-1)) = ∑q∈L,2/((q:ℚ)-1) := by
    apply sum_congr rfl
    intro q hq
    have gt : (3:ℚ)<q := by exact_mod_cast (pr q (lp hq)).2
    dsimp [weight]; field_simp [show (q:ℚ)-1≠0 by linarith]; ring
  rw [sumEq] at sumB
  change 1-(D:ℚ)/K-2/(2:ℚ)^100≤_
  linarith

end ZComponents

/-! A finite certificate for components with a prescribed supply of threes. -/
namespace ZComponents
open Finset ZFrontier

structure Key_u2 where
  b : ℕ
  c : ℕ
  D : ℕ
  X : Finset ℕ
  deriving DecidableEq

structure Realizes_u2 (t : Key_u2) where
  F : ℕ
  m : ℕ
  P : Finset ℕ
  source_pos : 0<F
  lo : (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F
  hi : (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m
  pr : ∀q∈P,q.Prime ∧ 3<q ∧ t.b<q ∧ q∉({5,7,13,17,19,103,617,398581}:Finset ℕ)
  ends : ∀f∈t.X,f.Prime ∧ 3<f ∧ f≤t.b
  balance : F*t.D*(∏q∈P,(q+1))=2^m*(3^t.c*(∏f∈t.X,f))*(∏q∈P,q)

abbrev Impossible_u2 (t : Key_u2) := Realizes_u2 t → False
def shape_u2 (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
def child_u2 (t : Key_u2) (k j : ℕ) (U : Finset ℕ) : Key_u2 :=
  let y:=shape_u2 k j U
  ⟨y,t.c-j,t.D*2^k,insert y (t.X \ U)⟩

def sameKey_u2 (s t : Key_u2) : Bool :=
  s.b == t.b && s.c == t.c && s.D == t.D && decide (s.X=t.X)

theorem sameKey_iff_u2 {s t : Key_u2} : sameKey_u2 s t=true ↔ s=t := by
  cases s; cases t
  simp [sameKey_u2,and_assoc]

theorem abundant_u2 (t : Key_u2) (num : (1+1/(2:ℚ)^100)*(3^t.c*(∏f∈t.X,f):ℕ)<t.D) : Impossible_u2 t := by
  intro r
  let K:=3^t.c*(∏f∈t.X,f)
  have pp : 0<∏q∈r.P,q := prod_pos (fun q h=>(r.pr q h).1.pos)
  have lifts : (∏q∈r.P,q)≤∏q∈r.P,(q+1) := prod_le_prod' (fun _ _ => Nat.le_succ _)
  have h : r.F*t.D≤2^r.m*K := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ lifts).trans_eq r.balance) pp
  have hq : (r.F:ℚ)*t.D≤(2:ℚ)^r.m*K := by exact_mod_cast h
  have upper := mul_le_mul_of_nonneg_right r.lo (show (0:ℚ)≤K by positivity)
  have pos : (0:ℚ)<r.F := by exact_mod_cast r.source_pos
  change (1+1/(2:ℚ)^100)*(K:ℚ)<t.D at num
  nlinarith only [hq,upper,mul_pos pos (sub_pos.mpr num)]

structure Data_u2 where
  z : ℕ
  H : ℕ
  e : ℕ
  rate : ℚ
  cost : ℕ→ℚ

def PriceOK_u2 (t : Key_u2) (h : Data_u2) : Prop :=
  2≤h.H ∧ 2≤h.e ∧ (t.D:ℚ)/(3^t.c*(∏f∈t.X,f):ℕ)≤1 ∧
  2/((h.H:ℚ)-1)≤h.rate ∧ (∀f∈t.X,2/((h.H:ℚ)-1)≤h.cost f) ∧
  (∀k : Fin h.e,let q:=2^k.val-1; q<h.z ∨ q∈({5,7,13,17,19,103,617,398581}:Finset ℕ) ∨ ZSearch.possiblePrime_u2 q=false) ∧
  8/(3*((2:ℚ)^h.e-2))+((t.c:ℚ)*h.rate+∑f∈t.X,h.cost f)<
   1-(t.D:ℚ)/(3^t.c*(∏f∈t.X,f):ℕ)-2/(2:ℚ)^100

def Table_u2 (t : Key_u2) (h : Data_u2) : Prop :=
  ∀k : Fin ((h.H+1).log2+1), ∀j : Fin (t.c+1), ∀U∈t.X.powerset,
    let q:=shape_u2 k j U
    1≤k.val → h.z≤q → q≤h.H → j.val≠0 ∨ U.Nonempty →
    (2/((q:ℚ)-1) ≤ (j.val:ℚ)*h.rate+∑f∈U,h.cost f) ∨ ZSearch.possiblePrime_u2 q=false

def Edges_u2 (t : Key_u2) (z : ℕ) (kids : List Key_u2) : Prop :=
  ∀k : Fin ((z+1).log2+1),∀j : Fin (t.c+1),∀U∈t.X.powerset,
    let y:=shape_u2 k j U
    1≤k.val → t.b<y → y<z → y∉({5,7,13,17,19,103,617,398581}:Finset ℕ) →
    kids.any (sameKey_u2 (child_u2 t k j U))=true ∨ ZSearch.possiblePrime_u2 y=false

set_option synthInstance.maxSize 1024 in
instance (t : Key_u2) (h : Data_u2) : Decidable (PriceOK_u2 t h) := by unfold PriceOK_u2; infer_instance
instance (t : Key_u2) (h : Data_u2) : Decidable (Table_u2 t h) := by unfold Table_u2; infer_instance
instance (t : Key_u2) (z : ℕ) (xs : List Key_u2) : Decidable (Edges_u2 t z xs) := by unfold Edges_u2; infer_instance

theorem price_cut_u2 {t : Key_u2} {h : Data_u2} (ok : PriceOK_u2 t h) (table : Table_u2 t h)
    (r : Realizes_u2 t) (allBig : ∀q∈r.P,h.z≤q) : False := by
  classical
  obtain ⟨Hmin,he,below,cr,cp,mt,close⟩:=ok
  have pr (q) (hq:q∈r.P) := And.intro (r.pr q hq).1 (r.pr q hq).2.1
  have px (f) (hf:f∈t.X) := (r.ends f hf).1
  have x2 : 2∉t.X := fun h=> (by decide : ¬3<2) (r.ends 2 h).2.1
  have x3 : 3∉t.X := fun h=> (lt_irrefl _) (r.ends 3 h).2.1
  have apart (q) (hq:q∈r.P) (xin:q∈t.X) := (Nat.not_le_of_lt (r.pr q hq).2.2.1) (r.ends q xin).2.2
  obtain ⟨L,sub,term,gap⟩ := component_gap_u2 pr px apart r.balance r.hi below
  have pos : 0<(h.H:ℚ)-1 := by
    have : (2:ℚ)≤h.H := by exact_mod_cast Hmin
    linarith
  have cb : 0≤2/((h.H:ℚ)-1) := by positivity
  have cover (y) (hy:y∈r.P) (trm:∀q∈r.P,¬q∣y+1) (nm : ¬∃k:ℕ,y+1=2^k) :
      2/((y:ℚ)-1) ≤ ((oddShift_u2 y).factorization 3:ℚ)*h.rate+∑f∈t.X.filter (fun f=>f∣oddShift_u2 y),h.cost f := by
    apply component_price_u2 (H:=h.H) pr px x2 x3 r.balance cb cr cp _ _ hy trm nm (allBig y hy)
    · intro q hq
      have qt : (h.H:ℚ)<q := by exact_mod_cast hq
      rw [div_le_div_iff₀ (by linarith : 0<(q:ℚ)-1) pos]; linarith
    · intro k j U hu
      dsimp only
      intro kp lo hi prime used
      rcases table k j U hu kp lo hi used with good|bad
      · exact good
      · exact False.elim (Bool.noConfusion (bad.symm.trans (ZSearch.prime_passes_u2 prime)))
  have expFloor (q) (hq:q∈r.P) (k:ℕ) (eq:q+1=2^k) : h.e≤k := by
    by_contra! less
    have test := mt ⟨k,less⟩
    dsimp only at test
    rw [show 2^k-1=q by omega] at test
    rcases test with a|a|a
    · exact (Nat.not_lt_of_ge (allBig q hq)) a
    · exact (r.pr q hq).2.2.2 a
    · exact Bool.noConfusion (a.symm.trans (ZSearch.prime_passes_u2 (pr q hq).1))
  let M := L.filter (fun q=>∃k:ℕ,q+1=2^k)
  let T := L.filter (fun q=>¬∃k:ℕ,q+1=2^k)
  have ot (q) (hq:q∈T) := (mem_filter.mp hq : q∈L ∧ ¬∃ k:ℕ,q+1=2^k)
  have tsub : T⊆r.P := fun q hq=>sub (ot q hq).1
  have nz (q) (_:q∈T) : oddShift_u2 q≠0 := fun z =>
    (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q)) (by change 2∣oddShift_u2 q; rw [z]; exact dvd_zero _)
  obtain ⟨charge,one⟩ := allocation_u2 nz px x3 (comp_budget_u2 pr r.balance tsub (fun y hy=>term y (ot y hy).1))
  let W := fun q : ℕ=>2/((q:ℚ)-1)
  have tB : (∑q∈T,W q) ≤ (t.c:ℚ)*h.rate+∑f∈t.X,h.cost f := by
    apply price_bound_u2 (cb.trans cr) (fun f hf=>cb.trans (cp f hf)) (fun q _=>filter_subset _ t.X)
      (fun f hf q hq s hs dq ds=>one f hf q hq s hs (mem_filter.mp dq).2 (mem_filter.mp ds).2) charge
    intro q hq
    exact cover q (tsub hq) (term q (ot q hq).1) (ot q hq).2
  have mB : (∑q∈M,W q) ≤ 8/(3*((2:ℚ)^h.e-2)) := by
    apply mersenne_excess_sum_u2 he
    intro q hq
    obtain ⟨qo,k,eq⟩ := mem_filter.mp hq
    have qP := sub qo
    have qp := (pr q qP).1
    have big := (pr q qP).2
    have primeK := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k)
      (by rintro rfl; norm_num at eq; omega) (by convert qp using 1; omega)).2
    have nk2 : k≠2 := by rintro rfl; norm_num at eq; omega
    exact ⟨k,expFloor q qP k eq,primeK.mod_two_eq_one_iff_ne_two.mpr nk2,eq⟩
  have split : (∑q∈M,W q)+(∑q∈T,W q) = ∑q∈L,W q := sum_filter_add_sum_filter_not _ _ _
  change _ ≤ ∑q∈L,W q at gap
  linarith only [gap,close,split,tB,mB]

theorem certify_u2 {t : Key_u2} {h : Data_u2} {kids : List Key_u2}
    (ok : PriceOK_u2 t h) (tab : Table_u2 t h) (edges : Edges_u2 t h.z kids)
    (children : ∀k∈kids, Impossible_u2 k) : Impossible_u2 t := by
  intro r
  by_cases big : ∀q∈r.P,h.z≤q
  · exact price_cut_u2 ok tab r big
  push_neg at big
  obtain ⟨q,hq,smallq⟩:=big
  let p:=r.P.min' ⟨q,hq⟩
  have pm : p∈r.P := r.P.min'_mem _
  have least (v) (hv:v∈r.P) : p≤v := r.P.min'_le v hv
  have small := (least q hq).trans_lt smallq
  have pr (v) (hv:v∈r.P) := And.intro (r.pr v hv).1 (r.pr v hv).2.1
  have px (f) (hf:f∈t.X) := (r.ends f hf).1
  have x2 : 2∉t.X := fun h=> (by decide : ¬3<2) (r.ends 2 h).2.1
  have x3 : 3∉t.X := fun h=> (lt_irrefl _) (r.ends 3 h).2.1
  obtain ⟨k,kp,kz,jc,us,sh⟩ := component_coordinates_u2 pr px x2 x3 r.balance pm
    (least_has_no_child_u2 pr pm least) (Nat.le_of_lt small)
  let U:=t.X.filter (fun f=>f∣oddShift_u2 p)
  let j:=(oddShift_u2 p).factorization 3
  have y : shape_u2 k j U=p := by unfold shape_u2; change p+1=2^k*3^j*(∏f∈U,f) at sh; rw [←sh]; omega
  obtain good|bad := edges ⟨k,Nat.lt_succ_of_le kz⟩ ⟨j,Nat.lt_succ_of_le jc⟩ U us kp
    (y ▸ (r.pr p pm).2.2.1) (y ▸ small) (y ▸ (r.pr p pm).2.2.2)
  · obtain ⟨v,hv,qv⟩:=List.any_eq_true.mp good
    have member : child_u2 t k j U∈kids := (sameKey_iff_u2.mp qv) ▸ hv
    apply children _ member
    change Realizes_u2 ⟨shape_u2 k j U,t.c-j,t.D*2^k,insert (shape_u2 k j U) (t.X \ U)⟩
    rw [y]
    have gt := (r.pr p pm).2.2.1
    have fresh : p∉t.X := fun h => (Nat.not_le_of_lt gt) (r.ends p h).2.2
    refine ⟨r.F,r.m,r.P.erase p,r.source_pos,r.lo,r.hi,?_,?_,?_⟩
    · intro f hf
      have hh := r.pr f (mem_of_mem_erase hf)
      exact ⟨hh.1,hh.2.1,lt_of_le_of_ne (least f (mem_of_mem_erase hf)) (ne_of_mem_erase hf).symm,hh.2.2.2⟩
    · intro f hf
      rcases mem_insert.mp hf with rfl|h
      · exact ⟨(pr p pm).1,(pr p pm).2,le_rfl⟩
      · have hh:=r.ends f (mem_sdiff.mp h).1
        exact ⟨hh.1,hh.2.1,hh.2.2.trans gt.le⟩
    · exact component_step_u2 pm fresh (mem_powerset.mp us) jc (fun f hf=>(px f hf).pos) sh r.balance
  · exact Bool.noConfusion (bad.symm.trans (ZSearch.prime_passes_u2 (y ▸ (pr p pm).1)))

end ZComponents

/-! A complementary component with zero ternary charge. -/
namespace ZComponents
open Finset ZFrontier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem no_zero_complement_u2 {T G Y : ℕ} {P : Finset ℕ}
    (large : 6≤T) (composite : ¬(T+1).Prime)
    (big : 2^T≤Y) (factor : (2^T+1)*G=2^T*Y+1)
    (pr : ∀q∈P,q.Prime ∧ 3<q) (power : ∃v : ℕ, Y=2^v)
    (balance : G*(∏q∈P,(q+1))=Y*(∏q∈P,q)) : False := by
  let Z : ℕ := 2^T
  change (Z+1)*G=Z*Y+1 at factor
  change Z≤Y at big
  have z4 : 4≤Z := (by decide : 4≤2^6).trans (Nat.pow_le_pow_right (by decide) large)
  have yp : 0<Y := by omega
  have gy : G≤Y := by nlinarith only [factor,big,z4]
  have zy : Z*(Y-G)<G := by
    have diff : Y-G+G=Y := Nat.sub_add_cancel gy
    nlinarith only [factor,congrArg (Z*·) diff]
  have floorP (q) (hq:q∈P) : Z<q := by
    have product : 0<∏p∈P.erase q,p := prod_pos (fun p hp=>(pr p (mem_of_mem_erase hp)).1.pos)
    have inc : (∏p∈P.erase q,p)≤∏p∈P.erase q,(p+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
    have eq:=balance
    rw [←mul_prod_erase P (fun p=>p+1) hq,←mul_prod_erase P (fun p=>p) hq] at eq
    have qineq : (G*(q+1))*(∏p∈P.erase q,p)≤(Y*q)*(∏p∈P.erase q,p) := by
      have step:=Nat.mul_le_mul_left (G*(q+1)) inc
      simpa only [mul_assoc] using step.trans_eq (by simpa only [mul_assoc] using eq)
    have qb:=Nat.le_of_mul_le_mul_right qineq product
    by_contra! no
    have d : Y-G+G=Y := Nat.sub_add_cancel gy
    nlinarith only [zy,qb,congrArg (·*q) d,Nat.mul_le_mul_right (Y-G) no]
  have pp (q) (hq:q∈P) : q.Prime ∧ q≠2 := ⟨(pr q hq).1,by have := (pr q hq).2; omega⟩
  have only2 (q : ℕ) (pq:q.Prime) (d:q∣Y) : q∈({2}:Finset ℕ) := by
    obtain ⟨v,hv⟩:=power
    rw [hv] at d
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow d))
  have twice : (2^0+1)*G*(∏p∈P,(p+1))=2^(0+1)*Y*(∏p∈P,p) := by
    simpa [mul_assoc] using congrArg (fun t : ℕ=>2*t) balance
  let W:=fun q:ℕ=>((q:ℚ)+1)/((q:ℚ)-1)
  obtain ⟨L,sub,leaf,low⟩:=master_gen (m:=0) pp only2 yp twice W
    (fun q h=>⟨one_add_le_B (pr q h).1.two_le,le_rfl⟩) (fun _ _ _ _ _ _ bad=>(bad rfl).elim)
  have allM (q) (hq:q∈L) : ∃k:ℕ,T+2≤k ∧ k%2=1 ∧ q+1=2^k := by
    have fac (p : ℕ) (hp:p.Prime) (d:p∣q+1) : p=2 := by
      by_contra no
      exact no (mem_singleton.mp (leaf q hq p hp no d))
    let k := (q+1).primeFactorsList.length
    have eq : q+1=2^k := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q) (fun hp hd=>fac _ hp hd)
    have qprime := (pr q (sub hq)).1
    have qbig := (pr q (sub hq)).2
    have pk := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k)
      (by intro e; rw [e] at eq; norm_num at eq; omega) (by convert qprime using 1; omega)).2
    have kodd := pk.mod_two_eq_one_iff_ne_two.mpr (by intro e; rw [e] at eq; norm_num at eq; omega)
    have kt : T<k := by
      by_contra! no
      have le := Nat.pow_le_pow_right (by decide : 0<2) no
      have lt := floorP q (sub hq)
      change 2^T<q at lt; omega
    have ne : k≠T+1 := fun e=>composite (e ▸ pk)
    exact ⟨k,by omega,kodd,eq⟩
  have tail := mersenne_excess_sum_u2 (by omega : 2≤T+2) allM
  have wt (q) (hq:q∈L) : 1≤W q := by
    have := one_add_le_B (pr q (sub hq)).1.two_le
    dsimp [W]; linarith [show 0≤1/(q:ℚ) by positivity]
  have rhs : 1≤((G:ℚ)/Y)*(∏q∈L,W q) := by norm_num at low; linarith only [low]
  have gap:=gap_of_prod_u2 wt (show (0:ℚ)≤(G:ℚ)/Y by positivity) rhs
  have mass : (∑q∈L,(W q-1))=∑q∈L,2/((q:ℚ)-1) := by
    apply sum_congr rfl; intro q hq
    have gt : (3:ℚ)<q := by exact_mod_cast (pr q (sub hq)).2
    dsimp [W]; field_simp [show (q:ℚ)-1≠0 by linarith]; ring
  rw [mass] at gap
  have zp : (0:ℚ)<Z := by exact_mod_cast (show 0<Z by omega)
  have lower : (4:ℚ)≤Z := by exact_mod_cast z4
  have yy : (0:ℚ)<Y := by exact_mod_cast yp
  have yz : (Z:ℚ)≤Y := by exact_mod_cast big
  have eqQ : ((Z:ℚ)+1)*G=Z*Y+1 := by exact_mod_cast factor
  have z8 : (8:ℚ)≤Z := by exact_mod_cast ((by decide : 8≤(2:ℕ)^6).trans (Nat.pow_le_pow_right (by decide) large))
  have identity : 1-(G:ℚ)/Y=(Y-1)/(((Z:ℚ)+1)*Y) := by
    field_simp [ne_of_gt yy,show (Z:ℚ)+1≠0 by linarith]; nlinarith only [eqQ]
  have strong : 3/(4*(Z:ℚ))<1-(G:ℚ)/Y := by
    rw [identity,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr yz) (show 0≤(Z:ℚ)-3 by linarith),
      mul_nonneg (sub_nonneg.mpr z8) (le_of_lt zp),zp]
  have denom : 0<3*(4*(Z:ℚ)-2) := by linarith
  have weak : (8:ℚ)/(3*(4*(Z:ℚ)-2))<3/(4*(Z:ℚ)) := by
    rw [div_lt_div_iff₀ denom (by positivity)]; linarith
  have zpwr : (2:ℚ)^(T+2)=4*(Z:ℚ) := by dsimp [Z]; push_cast; rw [pow_add]; ring
  rw [zpwr] at tail
  linarith only [gap,tail,strong,weak]

end ZComponents


/-! Identify the dyadic normalization of both source components. -/
namespace ZComponents
open Finset

def level_u2 (h : ℕ) := (3^h).log2

theorem levels_u2 {h : ℕ} (hh:h≤9) :
    2^(level_u2 h)≤3^h ∧ 3^h<2^(level_u2 h+1) ∧ level_u2 h≤14 := by
  interval_cases h <;> decide +kernel

theorem dyadic_split_u2 {A B a : ℕ} (eq : A*B=2^(a-14)*3^9) :
    ∃ u h : ℕ,u≤a-14 ∧ h≤9 ∧ A=2^u*3^h ∧ B=2^(a-14-u)*3^(9-h) := by
  have cd : A∣2^(a-14)*3^9 := eq ▸ dvd_mul_right A B
  obtain ⟨f,g,df,dg,fg⟩ := exists_dvd_and_dvd_of_dvd_mul cd
  obtain ⟨u,hu,fu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp df
  obtain ⟨h,hh,gh⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dg
  rw [fu,gh] at fg
  refine ⟨u,h,hu,hh,fg,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (n:=2^u*3^h) (by positivity)
  conv_lhs => rw [←fg,eq]
  have x : 2^(a-14)=2^u*2^(a-14-u) := by rw [←pow_add]; congr 1; omega
  have y : 3^9=3^h*3^(9-h) := by rw [←pow_add]; congr 1; omega
  rw [x,y]; ring

theorem source_le_u2 {F C : ℕ} {P : Finset ℕ} (pr : ∀p∈P,0<p)
    (eq : F*(∏q∈P,(q+1))=C*(∏q∈P,q)) : F≤C := by
  have inc : (∏q∈P,q)≤∏q∈P,(q+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left F inc).trans_eq eq) (prod_pos pr)

theorem normalized_u2 {T a G u h : ℕ} (hh:h≤9) (tbig : 100≤T) (ta:T≤a)
    (factor : (2^T+1)*G=2^a+1) (lo : 2^T+1≤2^u*3^h)
    (hi : (2^u*3^h)*G≤2^(a-14)*3^9) : u+level_u2 h=T := by
  obtain ⟨low,high,_⟩:=levels_u2 hh
  have ga : 0<G := by
    by_contra! e
    have z:G=0 := by omega
    simp [z] at factor
  have pa : (16384:ℕ)*2^(a-14)=2^a := by
    calc 16384*2^(a-14) = 2^(14+(a-14)) := by rw [pow_add]; norm_num
         _ = 2^a := by congr 1; omega
  have up : 16384*(2^u*3^h)<19683*(2^T+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=G)
    have high' := Nat.mul_le_mul_left 16384 hi
    calc 16384*(2^u*3^h)*G ≤ 2^a*19683 := by
           calc _ = 16384*((2^u*3^h)*G) := by ring
                _ ≤ 16384*(2^(a-14)*3^9) := high'
                _ = 2^a*19683 := by rw [←pa]; ring
         _ < 19683*(2^T+1)*G := by nlinarith only [factor]
  apply Nat.le_antisymm
  · by_contra! more
    have lead : 2^(T+1)≤2^(u+level_u2 h) := Nat.pow_le_pow_right (by decide) more
    have cmp := Nat.mul_le_mul_left (2^u) low
    rw [pow_add 2 u (level_u2 h)] at lead
    have zz : 1048576≤(2:ℕ)^T := (by decide : 1048576≤2^20).trans (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_succ] at lead
    omega
  · by_contra! less
    have lead : 2^(u+(level_u2 h+1))≤2^T := Nat.pow_le_pow_right (by decide) (by omega)
    have cmp:=Nat.mul_lt_mul_of_pos_left high (by positivity : 0<2^u)
    rw [pow_add] at lead
    omega

theorem source_errors_u2 {T a G : ℕ} (big:100≤T) (le:T≤a)
    (factor : (2^T+1)*G=2^a+1) :
    0<G ∧ (2:ℚ)^T ≤ (1+1/(2:ℚ)^100)*((2:ℚ)^T+1) ∧
    (2:ℚ)^T+1 ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^T ∧
    (2:ℚ)^(a-T) ≤ (1+1/(2:ℚ)^100)*G ∧
    (G:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^(a-T) := by
  let Z : ℕ := 2^T
  let Y : ℕ := 2^(a-T)
  have za : Z*Y=2^a := by dsimp [Y,Z]; rw [←pow_add]; congr 1; omega
  rw [←za] at factor
  change (Z+1)*G=Z*Y+1 at factor
  have g : 0<G := by
    by_contra! bad
    have hg:G=0 := by omega
    simp [hg] at factor
  have yy : 0<Y := by dsimp [Y]; positivity
  have bound : (2:ℕ)^100≤Z := Nat.pow_le_pow_right (by decide) big
  have eq : ((Z:ℚ)+1)*G=Z*Y+1 := by exact_mod_cast factor
  have bnd : (2:ℚ)^100≤Z := by exact_mod_cast bound
  have zy : (0:ℚ)<Z := by dsimp [Z]; positivity
  have gy : G≤Y := by nlinarith only [factor,yy]
  have gyQ : (G:ℚ)≤Y := by exact_mod_cast gy
  have diff : 0≤(Y:ℚ)-G := sub_nonneg.mpr gyQ
  have diffZ:=mul_nonneg (sub_nonneg.mpr bnd) diff
  change 0<G ∧ (2:ℚ)^T≤_ ∧ _ ∧ _ ∧ _
  have zq : (Z:ℚ)=(2:ℚ)^T := by dsimp [Z]; push_cast; rfl
  have yq : (Y:ℚ)=(2:ℚ)^(a-T) := by dsimp [Y]; push_cast; rfl
  rw [←zq,←yq]
  refine ⟨g,?_,?_,?_,?_⟩
  · nlinarith only [zy]
  · linarith only [bnd]
  · nlinarith only [eq,diffZ]
  · linarith only [gyQ,show (0:ℚ)≤Y by positivity]


end ZComponents

/-! Bounds for the two exact dyadic valuations of the even exponent. -/
namespace ZComponents
open Finset

def component_root_u2 {h u d t F : ℕ} {P : Finset ℕ}
    (ht : u+d=t) (pf : 0<F)
    (lo : (2:ℚ)^t ≤ (1+1/(2:ℚ)^100)*F) (hi : (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^t)
    (pr : ∀p∈P,p.Prime ∧ 3<p ∧ p∉({5,7,13,17,19,103,617,398581}:Finset ℕ))
    (eq : F*(∏q∈P,(q+1))=2^u*3^h*(∏q∈P,q)) :
    Realizes_u2 ⟨3,h,2^d,∅⟩ := by
  refine ⟨F,t,P,pf,lo,hi,(fun p hp=>⟨(pr p hp).1,(pr p hp).2.1,(pr p hp).2⟩),(by simp),?_⟩
  dsimp only
  rw [←ht,pow_add]
  simp only [prod_empty,mul_one]
  linear_combination 2^d*eq

/-- Trees needed: ⟨3,2,8,∅⟩. -/
theorem exact_bound_u2 (key_2_8 : Impossible_u2 ⟨3,2,8,∅⟩)
    {T n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (ex:n.factorization 3=13)
    (tbig : 100≤T) (composite : ¬(T+1).Prime)
    (res : padicValNat 2 n%(2*T)=T) : padicValNat 2 n ≤ T := by
  classical
  let a:=padicValNat 2 n
  change a%(2*T)=T at res
  change a≤T
  by_contra! greater
  let m:=a/(2*T)
  have hm : a=T*(2*m+1) := by
    have id:=Nat.mod_add_div a (2*T)
    rw [res] at id
    change T+2*T*m=a at id
    linear_combination -id
  have posm : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro m0
    simp only [m0,mul_zero,zero_add,mul_one] at hm
    exact (Nat.ne_of_gt greater) hm
  have long : 3*T≤a := by nlinarith only [hm,Nat.mul_le_mul_left T posm]
  obtain ⟨P,pr,balance⟩:=stripped_u2 perfect rep ex
  change (2^a+1)*32768*(∏p∈P,(p+1))=2^(a+1)*19683*(∏p∈P,p) at balance
  have raw : (2^a+1)*(∏p∈P,(p+1))=2^(a-14)*3^9*(∏p∈P,p) := by
    have pow : (2:ℕ)^(a+1)=32768*2^(a-14) := by
      calc 2^(a+1)=2^(15+(a-14)) := by congr 1; omega
           _=32768*2^(a-14) := by rw [pow_add]; norm_num
    rw [pow] at balance
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<32768)
    linear_combination balance
  have fdiv : 2^T+1∣2^a+1 := by
    have odd : Odd (2*m+1) := ⟨m,rfl⟩
    have d:=odd.nat_add_dvd_pow_add_pow (2^T) 1
    simpa only [one_pow,←pow_mul,←hm] using d
  obtain ⟨G,fac⟩:=fdiv
  have eqFG : (2^T+1)*G*(∏p∈P,(p+1))=2^(a-14)*3^9*(∏p∈P,p) := by rw [←fac]; exact raw
  obtain ⟨L,R,_,un,C,D,cd,left,right⟩:=partition_source_u2 P (2^T+1) G _ (fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩) eqFG
  obtain ⟨u,h,hu,hh,cform,dform⟩:=dyadic_split_u2 cd
  have lp : L⊆P := un ▸ subset_union_left
  have rp : R⊆P := un ▸ subset_union_right
  have fl := source_le_u2 (fun p hp=>(pr p (lp hp)).1.pos) left
  have gr := source_le_u2 (fun p hp=>(pr p (rp hp)).1.pos) right
  rw [cform] at fl left
  rw [dform] at right
  have upper : (2^u*3^h)*G ≤ 2^(a-14)*3^9 := (Nat.mul_le_mul_left _ gr).trans_eq (by simpa [cform] using cd)
  have norm := normalized_u2 hh tbig greater.le fac.symm fl upper
  have lvS := (levels_u2 hh).2.2
  have compnorm : a-14-u + (14-level_u2 h)=a-T := by omega
  obtain ⟨gp,fl,fu,gl,gu⟩ := source_errors_u2 tbig greater.le fac.symm
  have lf := component_root_u2 norm (show 0<2^T+1 by positivity) (by exact_mod_cast fl) (by exact_mod_cast fu)
    (fun p hp=>pr p (lp hp)) left
  have rf := component_root_u2 compnorm gp gl gu (fun p hp=>pr p (rp hp)) right
  have hzero (hz:h=0) : False := by
    subst h
    have ll : level_u2 0=0 := by decide
    rw [ll,Nat.add_zero] at norm
    simp [norm] at left
    have impossible := source_le_u2 (fun p hp=>(pr p (lp hp)).1.pos) left
    omega
  have hfiv (hh5:h=9) : False := by
    subst h
    have l0 : 14-level_u2 9=0 := by decide +kernel
    rw [l0,Nat.add_zero] at compnorm
    simp only [Nat.sub_self,pow_zero,mul_one,compnorm] at right
    have twoT : T≤a-T := by omega
    have ff : (2^T+1)*G=2^T*2^(a-T)+1 := by rw [←pow_add,show T+(a-T)=a by omega]; exact fac.symm
    exact no_zero_complement_u2 (by omega) composite (Nat.pow_le_pow_right (by decide) twoT) ff
        (fun p hp=>⟨(pr p (rp hp)).1,(pr p (rp hp)).2.1⟩) ⟨_,rfl⟩ right
  interval_cases h
  · exact hzero rfl
  · exact abundant_u2 _ (by decide +kernel) rf
  · exact key_2_8 lf
  · exact abundant_u2 _ (by decide +kernel) rf
  · exact abundant_u2 _ (by decide +kernel) rf
  · exact abundant_u2 _ (by decide +kernel) rf
  · exact abundant_u2 _ (by decide +kernel) rf
  · exact key_2_8 rf
  · exact abundant_u2 _ (by decide +kernel) rf
  · exact hfiv rfl

end ZComponents

/-! Explicit finite component certificates. Each closed finite test is checked by the kernel. -/
namespace ZComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_0_u2 : Impossible_u2 ⟨61,1,8192,{47,61}⟩ := by
  apply certify_u2 (h:=⟨63,504,7,2/190,fun f=>if f=47 then 2/503 else if f=61 then 2/486 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_u2 : Impossible_u2 ⟨47,1,4096,{31,47}⟩ := by
  apply certify_u2 (h:=⟨63,252,7,2/190,fun f=>if f=31 then 2/251 else if f=47 then 2/251 else 0⟩) (kids:=[⟨61,1,8192,{47,61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_0_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_u2 : Impossible_u2 ⟨61,2,512,{61}⟩ := by
  apply certify_u2 (h:=⟨63,252,7,2/140,fun f=>if f=61 then 2/251 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_3_u2 : Impossible_u2 ⟨31,2,256,{31}⟩ := by
  apply certify_u2 (h:=⟨63,126,7,2/125,fun f=>if f=31 then 2/125 else 0⟩) (kids:=[⟨47,1,4096,{31,47}⟩,⟨61,2,512,{61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_u2
  · exact node_2_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_4_u2 : Impossible_u2 ⟨31,1,1024,{11,31}⟩ := abundant_u2 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_5_u2 : Impossible_u2 ⟨127,1,4096,{11,127}⟩ := by
  apply certify_u2 (h:=⟨130,520,13,2/173,fun f=>if f=11 then 2/519 else if f=127 then 2/519 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_6_u2 : Impossible_u2 ⟨23,0,256,{11,23}⟩ := abundant_u2 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_7_u2 : Impossible_u2 ⟨6007,0,8388608,{11,127,6007}⟩ := by
  apply certify_u2 (h:=⟨6069,388416,13,2/388415,fun f=>if f=11 then 2/388415 else if f=127 then 2/388415 else if f=6007 then 2/388415 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_8_u2 : Impossible_u2 ⟨751,0,1048576,{11,127,751}⟩ := by
  apply certify_u2 (h:=⟨6029,48232,13,2/48231,fun f=>if f=11 then 2/48231 else if f=127 then 2/48231 else if f=751 then 2/48231 else 0⟩) (kids:=[⟨6007,0,8388608,{11,127,6007}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_7_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_9_u2 : Impossible_u2 ⟨1033,0,131072,{127,1033}⟩ := by
  apply certify_u2 (h:=⟨1119,8952,13,2/8951,fun f=>if f=127 then 2/8951 else if f=1033 then 2/8262 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_10_u2 : Impossible_u2 ⟨127,0,65536,{11,47,127}⟩ := by
  apply certify_u2 (h:=⟨1038,4152,13,2/4151,fun f=>if f=11 then 2/4151 else if f=47 then 2/4151 else if f=127 then 2/4151 else 0⟩) (kids:=[⟨751,0,1048576,{11,127,751}⟩,⟨1033,0,131072,{127,1033}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_8_u2
  · exact node_9_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_11_u2 : Impossible_u2 ⟨47,0,512,{11,47}⟩ := by
  apply certify_u2 (h:=⟨128,512,13,2/511,fun f=>if f=11 then 2/511 else if f=47 then 2/511 else 0⟩) (kids:=[⟨127,0,65536,{11,47,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_10_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_12_u2 : Impossible_u2 ⟨127,1,16384,{43,127}⟩ := abundant_u2 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_13_u2 : Impossible_u2 ⟨47,0,2048,{43,47}⟩ := abundant_u2 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_14_u2 : Impossible_u2 ⟨191,0,8192,{43,191}⟩ := by
  apply certify_u2 (h:=⟨397,3176,13,2/3175,fun f=>if f=43 then 2/3175 else if f=191 then 2/3175 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_15_u2 : Impossible_u2 ⟨257,0,256,{257}⟩ := by
  apply certify_u2 (h:=⟨259,1036,13,2/1035,fun f=>if f=257 then 2/1035 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_16_u2 : Impossible_u2 ⟨43,1,128,{43}⟩ := by
  apply certify_u2 (h:=⟨258,1032,13,2/382,fun f=>if f=43 then 2/1031 else 0⟩) (kids:=[⟨127,1,16384,{43,127}⟩,⟨47,0,2048,{43,47}⟩,⟨191,0,8192,{43,191}⟩,⟨257,0,256,{257}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact node_12_u2
  · exact node_13_u2
  · exact node_14_u2
  · exact node_15_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_17_u2 : Impossible_u2 ⟨11,1,32,{11}⟩ := by
  apply certify_u2 (h:=⟨128,256,13,2/190,fun f=>if f=11 then 2/255 else 0⟩) (kids:=[⟨31,1,1024,{11,31}⟩,⟨127,1,4096,{11,127}⟩,⟨23,0,256,{11,23}⟩,⟨47,0,512,{11,47}⟩,⟨43,1,128,{43}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact node_4_u2
  · exact node_5_u2
  · exact node_6_u2
  · exact node_11_u2
  · exact node_16_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_18_u2 : Impossible_u2 ⟨127,0,4194304,{23,31,47,127}⟩ := by
  apply certify_u2 (h:=⟨140,1120,13,2/1119,fun f=>if f=23 then 2/366 else if f=31 then 2/990 else if f=47 then 2/750 else if f=127 then 2/1119 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_19_u2 : Impossible_u2 ⟨127,0,8388608,{23,47,61,127}⟩ := abundant_u2 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_20_u2 : Impossible_u2 ⟨751,0,16777216,{61,367,751}⟩ := by
  apply certify_u2 (h:=⟨763,6104,13,2/6103,fun f=>if f=61 then 2/1950 else if f=367 then 2/6103 else if f=751 then 2/6006 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_21_u2 : Impossible_u2 ⟨8191,0,1099511627776,{367,487,751,8191}⟩ := abundant_u2 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_22_u2 : Impossible_u2 ⟨11743,0,4294967296,{487,751,11743}⟩ := abundant_u2 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_23_u2 : Impossible_u2 ⟨15583,0,4294967296,{367,751,15583}⟩ := abundant_u2 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_24_u2 : Impossible_u2 ⟨6007,0,1073741824,{367,487,6007}⟩ := abundant_u2 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_25_u2 : Impossible_u2 ⟨751,0,134217728,{367,487,751}⟩ := by
  apply certify_u2 (h:=⟨26380,211040,17,2/211039,fun f=>if f=367 then 2/211039 else if f=487 then 2/211039 else if f=751 then 2/211039 else 0⟩) (kids:=[⟨8191,0,1099511627776,{367,487,751,8191}⟩,⟨11743,0,4294967296,{487,751,11743}⟩,⟨15583,0,4294967296,{367,751,15583}⟩,⟨6007,0,1073741824,{367,487,6007}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact node_21_u2
  · exact node_22_u2
  · exact node_23_u2
  · exact node_24_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_26_u2 : Impossible_u2 ⟨8191,0,137438953472,{47,487,733,8191}⟩ := abundant_u2 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_27_u2 : Impossible_u2 ⟨137803,0,8796093022208,{487,131071,137803}⟩ := by
  apply certify_u2 (h:=⟨149253,1194024,19,2/1194023,fun f=>if f=487 then 2/1194023 else if f=131071 then 2/1194023 else if f=137803 then 2/1194023 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_28_u2 : Impossible_u2 ⟨131071,0,2199023255552,{47,487,733,131071}⟩ := by
  apply certify_u2 (h:=⟨138727,1109816,19,2/1109815,fun f=>if f=47 then 2/770046 else if f=487 then 2/1109815 else if f=733 then 2/1109815 else if f=131071 then 2/1109815 else 0⟩) (kids:=[⟨137803,0,8796093022208,{487,131071,137803}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_27_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_29_u2 : Impossible_u2 ⟨751,0,268435456,{487,733,751}⟩ := abundant_u2 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_30_u2 : Impossible_u2 ⟨15583,0,536870912,{47,733,15583}⟩ := abundant_u2 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_31_u2 : Impossible_u2 ⟨733,0,16777216,{47,487,733}⟩ := by
  apply certify_u2 (h:=⟨132631,530524,19,2/530523,fun f=>if f=47 then 2/275604 else if f=487 then 2/530523 else if f=733 then 2/275604 else 0⟩) (kids:=[⟨8191,0,137438953472,{47,487,733,8191}⟩,⟨131071,0,2199023255552,{47,487,733,131071}⟩,⟨751,0,268435456,{487,733,751}⟩,⟨15583,0,536870912,{47,733,15583}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact node_26_u2
  · exact node_28_u2
  · exact node_29_u2
  · exact node_30_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_32_u2 : Impossible_u2 ⟨487,0,8388608,{47,367,487}⟩ := by
  apply certify_u2 (h:=⟨1097,8776,13,2/8775,fun f=>if f=47 then 2/8775 else if f=367 then 2/8775 else if f=487 then 2/8775 else 0⟩) (kids:=[⟨751,0,134217728,{367,487,751}⟩,⟨733,0,16777216,{47,487,733}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_25_u2
  · exact node_31_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_33_u2 : Impossible_u2 ⟨16381,0,140737488355328,{733,751,15607,16381}⟩ := abundant_u2 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_34_u2 : Impossible_u2 ⟨15607,0,70368744177664,{733,751,8191,15607}⟩ := by
  apply certify_u2 (h:=⟨43101,344808,17,2/344807,fun f=>if f=733 then 2/344807 else if f=751 then 2/344807 else if f=8191 then 2/262110 else if f=15607 then 2/344807 else 0⟩) (kids:=[⟨16381,0,140737488355328,{733,751,15607,16381}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_33_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_35_u2 : Impossible_u2 ⟨16381,0,17592186044416,{733,751,1951,16381}⟩ := by
  apply certify_u2 (h:=⟨40500,324000,17,2/323999,fun f=>if f=733 then 2/323999 else if f=751 then 2/323999 else if f=1951 then 2/249726 else if f=16381 then 2/323999 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_36_u2 : Impossible_u2 ⟨8191,0,8796093022208,{733,751,1951,8191}⟩ := by
  apply certify_u2 (h:=⟨18267,146136,17,2/146135,fun f=>if f=733 then 2/146135 else if f=751 then 2/146135 else if f=1951 then 2/146135 else if f=8191 then 2/146135 else 0⟩) (kids:=[⟨15607,0,70368744177664,{733,751,8191,15607}⟩,⟨16381,0,17592186044416,{733,751,1951,16381}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_34_u2
  · exact node_35_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_37_u2 : Impossible_u2 ⟨8191,0,70368744177664,{733,1951,6007,8191}⟩ := abundant_u2 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_38_u2 : Impossible_u2 ⟨131071,0,9007199254740992,{733,6007,15607,131071}⟩ := abundant_u2 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_39_u2 : Impossible_u2 ⟨1048573,0,72057594037927936,{733,6007,15607,1048573}⟩ := abundant_u2 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_40_u2 : Impossible_u2 ⟨524287,0,36028797018963968,{733,6007,15607,524287}⟩ := by
  apply certify_u2 (h:=⟨2418814,9675256,31,2/9675255,fun f=>if f=733 then 2/9675255 else if f=6007 then 2/9675255 else if f=15607 then 2/9675255 else if f=524287 then 2/9675255 else 0⟩) (kids:=[⟨1048573,0,72057594037927936,{733,6007,15607,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_39_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_41_u2 : Impossible_u2 ⟨524287,0,1152921504606846976,{733,6007,499423,524287}⟩ := abundant_u2 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_42_u2 : Impossible_u2 ⟨499423,0,2199023255552,{733,6007,499423}⟩ := by
  apply certify_u2 (h:=⟨2045396,8181584,31,2/8181583,fun f=>if f=733 then 2/8181583 else if f=6007 then 2/8181583 else if f=499423 then 2/8181583 else 0⟩) (kids:=[⟨524287,0,1152921504606846976,{733,6007,499423,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_41_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_43_u2 : Impossible_u2 ⟨15607,0,68719476736,{733,6007,15607}⟩ := by
  apply certify_u2 (h:=⟨554557,2218228,31,2/2218227,fun f=>if f=733 then 2/2218227 else if f=6007 then 2/2218227 else if f=15607 then 2/2218227 else 0⟩) (kids:=[⟨131071,0,9007199254740992,{733,6007,15607,131071}⟩,⟨524287,0,36028797018963968,{733,6007,15607,524287}⟩,⟨499423,0,2199023255552,{733,6007,499423}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_38_u2
  · exact node_40_u2
  · exact node_42_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_44_u2 : Impossible_u2 ⟨6007,0,8589934592,{733,1951,6007}⟩ := by
  apply certify_u2 (h:=⟨22799,182392,17,2/182391,fun f=>if f=733 then 2/182391 else if f=1951 then 2/182391 else if f=6007 then 2/182391 else 0⟩) (kids:=[⟨8191,0,70368744177664,{733,1951,6007,8191}⟩,⟨15607,0,68719476736,{733,6007,15607}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_37_u2
  · exact node_43_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_45_u2 : Impossible_u2 ⟨1951,0,1073741824,{733,751,1951}⟩ := by
  apply certify_u2 (h:=⟨8238,65904,17,2/65903,fun f=>if f=733 then 2/65903 else if f=751 then 2/65903 else if f=1951 then 2/15606 else 0⟩) (kids:=[⟨8191,0,8796093022208,{733,751,1951,8191}⟩,⟨6007,0,8589934592,{733,1951,6007}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_36_u2
  · exact node_44_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_46_u2 : Impossible_u2 ⟨751,0,33554432,{61,733,751}⟩ := by
  apply certify_u2 (h:=⟨2043,130752,13,2/130751,fun f=>if f=61 then 2/31230 else if f=733 then 2/130751 else if f=751 then 2/6006 else 0⟩) (kids:=[⟨1951,0,1073741824,{733,751,1951}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_45_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_47_u2 : Impossible_u2 ⟨733,0,2097152,{47,61,733}⟩ := by
  apply certify_u2 (h:=⟨757,6056,13,2/6055,fun f=>if f=47 then 2/6055 else if f=61 then 2/1950 else if f=733 then 2/6055 else 0⟩) (kids:=[⟨751,0,33554432,{61,733,751}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_46_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_48_u2 : Impossible_u2 ⟨367,0,1048576,{47,61,367}⟩ := by
  apply certify_u2 (h:=⟨758,3032,13,2/3031,fun f=>if f=47 then 2/3031 else if f=61 then 2/1950 else if f=367 then 2/3031 else 0⟩) (kids:=[⟨751,0,16777216,{61,367,751}⟩,⟨487,0,8388608,{47,367,487}⟩,⟨733,0,2097152,{47,61,733}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_20_u2
  · exact node_32_u2
  · exact node_47_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_49_u2 : Impossible_u2 ⟨751,0,8388608,{23,487,751}⟩ := by
  apply certify_u2 (h:=⟨763,6104,13,2/6103,fun f=>if f=23 then 2/1470 else if f=487 then 2/6103 else if f=751 then 2/6006 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_50_u2 : Impossible_u2 ⟨487,0,524288,{23,47,487}⟩ := by
  apply certify_u2 (h:=⟨753,3012,13,2/3011,fun f=>if f=23 then 2/1470 else if f=47 then 2/3011 else if f=487 then 2/3011 else 0⟩) (kids:=[⟨751,0,8388608,{23,487,751}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_49_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_51_u2 : Impossible_u2 ⟨61,0,65536,{23,47,61}⟩ := by
  apply certify_u2 (h:=⟨488,1952,13,2/1951,fun f=>if f=23 then 2/1470 else if f=47 then 2/750 else if f=61 then 2/1950 else 0⟩) (kids:=[⟨127,0,8388608,{23,47,61,127}⟩,⟨367,0,1048576,{47,61,367}⟩,⟨487,0,524288,{23,47,487}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_19_u2
  · exact node_48_u2
  · exact node_50_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_52_u2 : Impossible_u2 ⟨47,0,32768,{23,31,47}⟩ := by
  apply certify_u2 (h:=⟨129,516,13,2/515,fun f=>if f=23 then 2/366 else if f=31 then 2/515 else if f=47 then 2/515 else 0⟩) (kids:=[⟨127,0,4194304,{23,31,47,127}⟩,⟨61,0,65536,{23,47,61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_18_u2
  · exact node_51_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_53_u2 : Impossible_u2 ⟨191,0,33554432,{23,61,127,191}⟩ := by
  apply certify_u2 (h:=⟨195,1560,13,2/1559,fun f=>if f=23 then 2/366 else if f=61 then 2/486 else if f=127 then 2/1559 else if f=191 then 2/1559 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_54_u2 : Impossible_u2 ⟨137,0,1048576,{61,127,137}⟩ := by
  apply certify_u2 (h:=⟨140,560,13,2/559,fun f=>if f=61 then 2/486 else if f=127 then 2/559 else if f=137 then 2/546 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_55_u2 : Impossible_u2 ⟨127,1,524288,{23,61,127}⟩ := by
  apply certify_u2 (h:=⟨193,772,13,2/382,fun f=>if f=23 then 2/366 else if f=61 then 2/486 else if f=127 then 2/771 else 0⟩) (kids:=[⟨191,0,33554432,{23,61,127,191}⟩,⟨137,0,1048576,{61,127,137}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_53_u2
  · exact node_54_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_56_u2 : Impossible_u2 ⟨61,1,4096,{23,61}⟩ := by
  apply certify_u2 (h:=⟨128,256,13,2/190,fun f=>if f=23 then 2/255 else if f=61 then 2/255 else 0⟩) (kids:=[⟨127,1,524288,{23,61,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_55_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_57_u2 : Impossible_u2 ⟨31,1,2048,{23,31}⟩ := by
  apply certify_u2 (h:=⟨63,504,7,2/190,fun f=>if f=23 then 2/366 else if f=31 then 2/503 else 0⟩) (kids:=[⟨47,0,32768,{23,31,47}⟩,⟨61,1,4096,{23,61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_52_u2
  · exact node_56_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_58_u2 : Impossible_u2 ⟨23,1,64,{23}⟩ := by
  apply certify_u2 (h:=⟨32,512,7,2/46,fun f=>if f=23 then 2/366 else 0⟩) (kids:=[⟨31,1,2048,{23,31}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_57_u2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_59_u2 : Impossible_u2 ⟨3,2,8,∅⟩ := by
  apply certify_u2 (h:=⟨32,64,7,2/46,fun f=>0⟩) (kids:=[⟨31,2,256,{31}⟩,⟨11,1,32,{11}⟩,⟨23,1,64,{23}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_3_u2
  · exact node_17_u2
  · exact node_58_u2
theorem key_2_8_proof_u2 : Impossible_u2 ⟨3,2,8,∅⟩ := node_59_u2
end ZComponents
private theorem h_1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨700, ?_⟩
  intro n perfect rep ex hodd _ hd357 _ _ _ _ _
  let a := padicValNat 2 n
  change a % 2 = 1 at hodd
  change 3 ∣ a ∨ 5 ∣ a ∨ 7 ∣ a at hd357
  change a ≤ 700
  by_contra! hgt
  have hd_ex : ∃ q : ℕ, 3 ≤ q ∧ q ≤ 7 ∧ q % 2 = 1 ∧ q ∣ a := by
    rcases hd357 with h3 | h5 | h7
    · exact ⟨3, by omega, by omega, by omega, h3⟩
    · exact ⟨5, by omega, by omega, by omega, h5⟩
    · exact ⟨7, by omega, by omega, by omega, h7⟩
  obtain ⟨q, hqlo, hqhi, hqmod, hqd⟩ := hd_ex
  let T := a / q
  have hTq : T * q = a := Nat.div_mul_cancel hqd
  have hT100 : 100 ≤ T := by
    by_contra! hlt
    have := Nat.mul_le_mul (by omega : T ≤ 99) hqhi
    omega
  have hTmod : T % 2 = 1 := by
    by_contra hne
    have hT0 : T % 2 = 0 := by omega
    have h0 : a % 2 = 0 := by
      rw [← hTq, Nat.mul_mod, hT0]
      simp
    omega
  have hcomp : ¬ (T + 1).Prime := by
    intro hp
    have hd : 2 ∣ T + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have heq : 2 = T + 1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  have hres : a % (2 * T) = T := by
    obtain ⟨k, hk⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
    have ha_eq : a = T + 2 * T * k := by
      calc a = T * q := hTq.symm
           _ = T * (2 * k + 1) := by rw [hk]
           _ = T + 2 * T * k := by ring
    rw [ha_eq, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hbound := ZComponents.exact_bound_u2 ZComponents.key_2_8_proof_u2
    perfect rep ex hT100 hcomp hres
  change a ≤ T at hbound
  have hbig : 2 * T ≤ a := by
    have := Nat.mul_le_mul_left T (by omega : 2 ≤ q)
    omega
  omega

/-! Exponent 13 component-certificate engine and exact bound for odd multiples. -/

namespace ZFrontier
open Finset

theorem sum_excess_product_u4 (L : Finset ℕ) (w : ℕ → ℚ)
    (hw : ∀ q ∈ L, 1 ≤ w q) :
    (1 - ∑q ∈ L, (w q - 1)) * (∏q ∈ L,w q) ≤ 1 := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert q L hq ih =>
    have hq1 := hw q (Finset.mem_insert_self q L)
    have hL (j) (hj : j∈L) := hw j (Finset.mem_insert_of_mem hj)
    have hS : 0 ≤ ∑j∈L,(w j-1) := Finset.sum_nonneg (fun j hj => sub_nonneg.mpr (hL j hj))
    have hP : 0 ≤ ∏j∈L,w j := Finset.prod_nonneg (fun j hj => le_trans zero_le_one (hL j hj))
    have hD := mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1)
       (add_nonneg (sub_nonneg.mpr hq1) hS)) hP
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    nlinarith only [ih hL,hD]

theorem gap_of_prod_u4 {L : Finset ℕ} {w : ℕ → ℚ} {x : ℚ}
    (hw : ∀ q ∈ L, 1 ≤ w q) (hx : 0 ≤ x)
    (h : 1 ≤ x*(∏q∈L,w q)) : 1-x ≤ ∑q∈L,(w q-1) := by
  let S : ℚ := ∑q∈L,(w q-1)
  let Z : ℚ := ∏q∈L,w q
  change 1-x ≤ S
  by_cases big : 1 ≤ S
  · linarith
  have hs : 0≤1-S := by linarith
  have hz : (1-S)*Z≤1 := sum_excess_product_u4 L w hw
  have z : 1-S ≤ x := calc
    1-S = (1-S)*1 := (mul_one _).symm
    _ ≤ (1-S)*(x*Z) := mul_le_mul_of_nonneg_left h hs
    _ = x*((1-S)*Z) := by ring
    _ ≤ x*1 := mul_le_mul_of_nonneg_left hz hx
    _ = x := mul_one _
  linarith

theorem step_shape_u4 {y b : ℕ} {X : Finset ℕ}
    (px : ∀ x∈X, x.Prime) (n2 : 2∉X) (n3 : 3∉X) (even : 2∣y+1)
    (oddD : (y+1) / 2^((y+1).factorization 2) ∣ 3^b * ∏ x∈X,x) :
    ∃ k j : ℕ, 1≤k ∧ j≤b ∧
      y+1 = 2^k * 3^j * ∏ x∈X.filter (fun x => x∣y+1),x := by
  classical
  let k := (y+1).factorization 2
  let t := (y+1)/2^k
  have split : y+1 = 2^k*t := (Nat.ordProj_mul_ordCompl_eq_self (y+1) 2).symm
  have kp : 1≤k := (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp even
  obtain ⟨d,e,hd,he,ht⟩ := exists_dvd_and_dvd_of_dvd_mul
    (show t ∣ 3^b * ∏x∈X,x from oddD)
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  have eqy : y+1 = 2^k*3^j*e := by rw [split,ht,mul_assoc]
  have sq : Squarefree (∏x∈X,x) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne => ?_)
      (fun p hp => (px p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (px p hp) (px q hq)).mpr ne)
  have free : Squarefree e := sq.squarefree_of_dvd he
  have nx : (∏x∈X,x)≠0 := Finset.prod_ne_zero_iff.mpr (fun x hx => (px x hx).ne_zero)
  have sub := Nat.primeFactors_mono he nx
  rw [Nat.primeFactors_prod px] at sub
  have filt : X.filter (fun x => x∣y+1) = e.primeFactors := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,dy⟩ := mem_filter.mp hx
      have c2 := (Nat.coprime_primes (px x hx) Nat.prime_two).mpr (fun h => n2 (h ▸ hx))
      have c3 := (Nat.coprime_primes (px x hx) Nat.prime_three).mpr (fun h => n3 (h ▸ hx))
      rw [eqy] at dy
      exact Nat.mem_primeFactors.mpr ⟨px x hx,
        ((c2.pow_right k).mul_right (c3.pow_right j)).dvd_of_dvd_mul_left dy,free.ne_zero⟩
    · intro hx
      refine mem_filter.mpr ⟨sub hx,?_⟩
      rw [eqy]
      exact (Nat.dvd_of_mem_primeFactors hx).trans (dvd_mul_left _ _)
  refine ⟨k,j,kp,hj,?_⟩
  rw [filt,Nat.prod_primeFactors_of_squarefree free]
  exact eqy

end ZFrontier

namespace ZFrontier
open Finset

def oddShift_u4 (y : ℕ) := (y+1)/2^((y+1).factorization 2)

theorem least_has_no_child_u4 {P : Finset ℕ} {y : ℕ} (pr : ∀q∈P,q.Prime ∧ 3<q)
    (hy : y∈P) (least : ∀q∈P,y≤q) : ∀q∈P,¬q∣y+1 := by
  intro q hq d
  have y2 : y≠2 := by have := (pr y hy).2; omega
  have q2 : q≠2 := by have := (pr q hq).2; omega
  have t := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
    (pr q hq).1 q2 (pr y hy).1 y2 d
  have := least q hq
  have := (pr q hq).2
  omega

end ZFrontier

namespace ZFrontier
open Finset

set_option maxHeartbeats 1200000 in
private theorem sum_fourfold_u4 (f : ℕ → ℚ) : ∀ (n : ℕ) (T : Finset ℕ) (x : ℚ),
    T.card=n → 0<x → (∀q∈T,x≤f q) →
    (∀q∈T,∀r∈T,q<r → 4*f q≤f r) →
    (∑q∈T, 2/f q) ≤ 8/(3*x) := by
  classical
  intro n
  induction n with
  | zero =>
    intro T x card hx _ _
    rw [Finset.card_eq_zero.mp card, Finset.sum_empty]
    positivity
  | succ n ih =>
    intro T x card hx lo step
    have ne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q,hq,small⟩ : ∃q∈T,∀r∈T,q≤r :=
      ⟨T.min' ne, Finset.min'_mem T ne, fun r hr => Finset.min'_le T r hr⟩
    have fq : 0<f q := hx.trans_le (lo q hq)
    have rest := ih (T.erase q) (4*f q)
      (by rw [Finset.card_erase_of_mem hq, card]; rfl) (by positivity)
      (fun r hr => step q hq r (Finset.mem_of_mem_erase hr)
        (lt_of_le_of_ne (small r (Finset.mem_of_mem_erase hr))
          (Finset.ne_of_mem_erase hr).symm))
      (fun y hy z hz => step y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz))
    rw [← Finset.add_sum_erase T _ hq]
    calc
      2/f q + (∑r∈T.erase q,2/f r) ≤ 2/f q+8/(3*(4*f q)) := add_le_add_right rest _
      _ = 8/(3*f q) := by field_simp [ne_of_gt fq] <;> ring
      _ ≤ 8/(3*x) := by
        rw [div_le_div_iff₀ (by positivity : 0<3*f q) (by positivity : 0<3*x)]
        linarith [lo q hq]

theorem mersenne_excess_sum_u4 {M : Finset ℕ} {e : ℕ} (he : 2≤e)
    (hm : ∀ p∈M, ∃ k:ℕ, e≤k ∧ k%2=1 ∧ p+1=2^k) :
    (∑p∈M, 2/((p:ℚ)-1)) ≤ 8/(3*((2:ℚ)^e-2)) := by
  have cap : 4≤(2:ℕ)^e := Nat.pow_le_pow_right (by decide : 0<2) he
  have cap' : (4:ℚ)≤(2:ℚ)^e := by exact_mod_cast cap
  refine sum_fourfold_u4 (fun p:ℕ => (p:ℚ)-1) M.card M ((2:ℚ)^e-2) rfl (by linarith) ?_ ?_
  · intro p hp
    obtain ⟨k,hk,_,eq⟩ := hm p hp
    have h : (2:ℕ)^e≤p+1 := by rw [eq]; exact Nat.pow_le_pow_right (by decide : 0<2) hk
    have h' : (2:ℚ)^e≤(p:ℚ)+1 := by exact_mod_cast h
    linarith
  · intro p hp r hr pr
    obtain ⟨k,_,hk,eq⟩ := hm p hp
    obtain ⟨j,_,hj,er⟩ := hm r hr
    have lt : k<j := by
      by_contra! kj
      have zz := Nat.pow_le_pow_right (by decide : 0<2) kj
      omega
    have kj : k+2≤j := by omega
    have jump : (4:ℕ)*(p+1)≤r+1 := calc
      4*(p+1) = (2:ℕ)^(k+2) := by rw [eq,pow_add]; ring
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide : 0<2) kj
      _ = r+1 := er.symm
    have z : (4:ℚ)*((p:ℚ)+1)≤(r:ℚ)+1 := by exact_mod_cast jump
    linarith

end ZFrontier

namespace ZFrontier
open Finset

/-- Any nonnegative set of endpoint prices and a price per unit of 3-adic
    valuation give an upper bound on the combined weight of the leaves. -/
theorem price_bound_u4 {S X : Finset ℕ} {c : ℕ} {rate : ℚ}
    {charge : ℕ → ℕ} {uses : ℕ → Finset ℕ} {weight price : ℕ → ℚ}
    (rate0 : 0≤rate) (price0 : ∀f∈X,0≤price f)
    (within : ∀y∈S,uses y⊆X)
    (unique : ∀f∈X,∀y∈S,∀z∈S,f∈uses y → f∈uses z → y=z)
    (total : (∑y∈S,charge y) ≤ c)
    (localBound : ∀y∈S,weight y ≤ (charge y:ℚ)*rate+∑f∈uses y,price f) :
    (∑y∈S,weight y) ≤ (c:ℚ)*rate+∑f∈X,price f := by
  classical
  have rows (y) (hy:y∈S) : (∑f∈uses y,price f) =
      ∑f∈X,if f∈uses y then price f else 0 := by
    rw [←Finset.sum_filter]
    congr 1
    ext f
    simp only [mem_filter]
    exact ⟨fun h => ⟨within y hy h,h⟩,fun h => h.2⟩
  have cols (f) (hf:f∈X) : (∑y∈S,if f∈uses y then price f else 0) ≤ price f := by
    rw [←Finset.sum_filter]
    have card : (S.filter (fun y => f∈uses y)).card ≤ 1 :=
      Finset.card_le_one.mpr (fun y hy z hz =>
        unique f hf y (mem_filter.mp hy).1 z (mem_filter.mp hz).1
          (mem_filter.mp hy).2 (mem_filter.mp hz).2)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast card) (price0 f hf)).trans_eq (one_mul _)
  have endpoints : (∑y∈S,∑f∈uses y,price f) ≤ ∑f∈X,price f := by
    simp_rw [Finset.sum_congr rfl rows, Finset.sum_comm (s:=S) (t:=X)]
    exact Finset.sum_le_sum cols
  have numeric : (∑y∈S,(charge y:ℚ)) ≤ (c:ℚ) := by exact_mod_cast total
  calc
    (∑y∈S,weight y) ≤ ∑y∈S,((charge y:ℚ)*rate+∑f∈uses y,price f) :=
      Finset.sum_le_sum localBound
    _ ≤ (c:ℚ)*rate+∑f∈X,price f := by
      rw [Finset.sum_add_distrib,←Finset.sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right numeric rate0) endpoints

end ZFrontier

namespace ZFrontier
open Finset

/-- The integer divisibility budget supplies the two packing constraints:
    total 3-adic charge and disjoint endpoint masks. -/
theorem allocation_u4 {S X : Finset ℕ} {c : ℕ} {u : ℕ → ℕ}
    (nonzero : ∀q∈S,u q≠0)
    (prime : ∀f∈X,f.Prime) (no3 : 3∉X)
    (mass : (∏q∈S,u q) ∣ 3^c*(∏f∈X,f)) :
    (∑q∈S,(u q).factorization 3) ≤ c ∧
    ∀f∈X,∀q∈S,∀r∈S,f∣u q → f∣u r → q=r := by
  classical
  have xNZ : (∏f∈X,f) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun f hf => (prime f hf).ne_zero)
  have uNZ : (∏q∈S,u q) ≠ 0 := Finset.prod_ne_zero_iff.mpr nonzero
  have cNZ : (3:ℕ)^c ≠ 0 := by positivity
  have bounded := (Nat.factorization_le_iff_dvd uNZ (Nat.mul_ne_zero cNZ xNZ)).mpr mass
  have cop3 : ¬3∣∏f∈X,f := by
    intro d
    obtain ⟨f,hf,df⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp d
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime f hf)).mp df
    exact no3 (eq ▸ hf)
  constructor
  · have b := bounded 3
    rw [Nat.factorization_prod_apply nonzero,Nat.factorization_mul cNZ xNZ,
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd cop3] at b
    simpa [Nat.factorization_pow, Nat.prime_three.factorization_self] using b
  · have sq : Squarefree (∏f∈X,f) := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq ne => ?_)
        (fun p hp => (prime p hp).squarefree)
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (prime p hp) (prime q hq)).mpr ne)
    intro f hf q hq r hr dq dr
    by_contra diff
    have sub : ({q,r}:Finset ℕ)⊆S := by simp [insert_subset_iff,hq,hr]
    have both : f*f ∣ ∏y∈S,u y := by
      have d := Finset.prod_dvd_prod_of_subset _ _ u sub
      rw [Finset.prod_pair diff] at d
      exact (Nat.mul_dvd_mul dq dr).trans d
    have c3 := ((Nat.coprime_primes (prime f hf) Nat.prime_three).mpr (fun e=>no3 (e ▸ hf))).pow_right c
    have repeatD := (c3.mul_left c3).dvd_of_dvd_mul_left (both.trans mass)
    exact (Nat.squarefree_iff_prime_squarefree.mp sq f (prime f hf)) repeatD

end ZFrontier

namespace ZSearch
def powMod_u4 (b e m : Nat) : Nat :=
  if e = 0 then 1%m else
    let h := powMod_u4 b (e/2) m
    let t := (h*h)%m
    if e%2 == 1 then (t*b)%m else t
termination_by e

def possiblePrime_u4 (p : Nat) : Bool := Id.run do
  if p ≤ 1 then return false
  for t in [2,3,5,7,11,13,17,19,23,29,31] do
    if p%t == 0 then return p == t
  return [2,3,5,7,11].all (fun t => powMod_u4 t p p == t%p)


theorem powMod_correct_u4 (b e m : ℕ) : powMod_u4 b e m = b^e % m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powMod_u4]
    split
    · rename_i h
      simp [h]
    · rename_i ne
      have small : e/2<e := by omega
      rw [ih _ small]
      by_cases parity : e%2=1
      · simp only [parity,beq_self_eq_true,ite_true]
        have ex : e = e/2+e/2+1 := by omega
        conv_rhs => rw [ex,pow_succ,pow_add]
        simp only [Nat.mul_mod_mod,Nat.mod_mul_mod]
      · have ex : e=e/2+e/2 := by omega
        have eq : (e%2==1)=false := by simpa using parity
        simp only [eq,Bool.false_eq_true,ite_false]
        conv_rhs => rw [ex,pow_add]
        simp only [Nat.mul_mod_mod,Nat.mod_mul_mod]

theorem fermat_necessary_u4 {p : ℕ} (hp : p.Prime) (b : ℕ) :
    powMod_u4 b p p = b % p := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [powMod_correct_u4]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact ZMod.pow_card _

set_option maxHeartbeats 1000000 in
theorem prime_passes_u4 {p : ℕ} (hp : p.Prime) : possiblePrime_u4 p = true := by
  have big : ¬p≤1 := by have := hp.two_le; omega
  have test (b : ℕ) : (powMod_u4 b p p == b%p)=true := by simp [fermat_necessary_u4 hp]
  have trial (t : ℕ) (ht:t.Prime) (d : p%t=0) : (p==t)=true := by
    have h := (Nat.prime_dvd_prime_iff_eq ht hp).mp (Nat.dvd_of_mod_eq_zero d)
    simp [h]
  by_cases tiny : p≤31
  · interval_cases p <;> first | decide +kernel | norm_num at hp
  have nd (t : ℕ) (ht : t.Prime) (lt : t≤31) : p%t≠0 := by
    intro dv
    have e := (Nat.prime_dvd_prime_iff_eq ht hp).mp (Nat.dvd_of_mod_eq_zero dv)
    omega
  have v2 := nd 2 (by norm_num) (by decide)
  have v3 := nd 3 (by norm_num) (by decide)
  have v5 := nd 5 (by norm_num) (by decide)
  have v7 := nd 7 (by norm_num) (by decide)
  have v11 := nd 11 (by norm_num) (by decide)
  have v13 := nd 13 (by norm_num) (by decide)
  have v17 := nd 17 (by norm_num) (by decide)
  have v19 := nd 19 (by norm_num) (by decide)
  have v23 := nd 23 (by norm_num) (by decide)
  have v29 := nd 29 (by norm_num) (by decide)
  have v31 := nd 31 (by norm_num) (by decide)
  simp [possiblePrime_u4,big,List.forIn_cons,List.forIn_nil,test,v2,v3,v5,v7,v11,v13,v17,v19,v23,v29,v31]

end ZSearch

namespace ZFrontier
open Finset

/-- A non-Mersenne terminal spends either a unit of 3 or an endpoint. -/
theorem terminal_spends_u4 {y c : ℕ} {X : Finset ℕ}
    (px : ∀f∈X,f.Prime) (nonM : ¬∃ k : ℕ,y+1=2^k)
    (ledger : oddShift_u4 y ∣ 3^c*(∏f∈X,f)) :
    1≤(oddShift_u4 y).factorization 3 ∨ ∃f∈X,f∣oddShift_u4 y := by
  have nz : oddShift_u4 y≠0 := fun eq => (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero y))
    (by change 2∣oddShift_u4 y; rw [eq]; exact dvd_zero _)
  have ne : oddShift_u4 y≠1 := by
    intro eq
    apply nonM
    refine ⟨(y+1).factorization 2,?_⟩
    have h := Nat.ordProj_mul_ordCompl_eq_self (y+1) 2
    change 2^((y+1).factorization 2)*oddShift_u4 y = y+1 at h
    simpa [eq] using h.symm
  let f := (oddShift_u4 y).minFac
  have pf := Nat.minFac_prime ne
  have fd : f∣oddShift_u4 y := Nat.minFac_dvd _
  rcases pf.dvd_mul.mp (fd.trans ledger) with d|d
  · have eq : f=3 := (Nat.prime_dvd_prime_iff_eq pf Nat.prime_three).mp (pf.dvd_of_dvd_pow d)
    exact Or.inl (Nat.prime_three.factorization_pos_of_dvd nz (eq ▸ fd))
  · obtain ⟨g,hg,dg⟩ := (pf.prime.dvd_finsetProd_iff _).mp d
    have eq : f=g := (Nat.prime_dvd_prime_iff_eq pf (px g hg)).mp dg
    exact Or.inr ⟨f,eq ▸ hg,fd⟩

end ZFrontier

/-! The initial balance: strip the primes forced by 1 + 3^13. -/
namespace ZComponents
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

set_option maxHeartbeats 2000000 in
theorem stripped_u4 {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (kernel : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (ex:n.factorization 3=13) :
    let a:=padicValNat 2 n
    ∃P : Finset ℕ,(∀p∈P,p.Prime ∧ 3<p ∧ p∉({5,7,13,17,19,103,617,398581}:Finset ℕ)) ∧
      (2^a+1)*32768*(∏p∈P,(p+1))=2^(a+1)*19683*(∏p∈P,p) := by
  classical
  dsimp only
  rw [←Nat.factorization_def n Nat.prime_two]
  let a:=n.factorization 2
  have nn := perfect.2.ne'
  have simple : ∀r∈n.primeFactors,r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr r2 r3
    have p := Nat.prime_of_mem_primeFactors hr
    have positive := p.factorization_pos_of_dvd nn (Nat.dvd_of_mem_primeFactors hr)
    have less : ¬2≤n.factorization r := fun g => r3 ((kernel r).mp
      ⟨p,r2,(p.pow_dvd_iff_le_factorization nn).mpr g⟩)
    omega
  have h3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    Nat.dvd_of_factorization_pos (p:=3) (n:=n) (by omega),nn⟩
  let Q := (n.primeFactors.erase 2).filter (fun r => ¬r∈({3}:Finset ℕ))
  obtain ⟨hp,E⟩ := kernel_balance_one perfect h3 (by decide) simple
  rw [ex] at E
  change (2^a+1)*(1+3^13)*(∏p∈Q,(p+1))=2^(a+1)*3^13*∏p∈Q,p at E
  have F := facts hp (prime_dvd_three_pow (e:=13)) E
  have down {p q : ℕ} (pP:p∈Q) (pq:q.Prime) (n2:q≠2) (n3:q≠3) (d:q∣p+1) : q∈Q :=
    F.1 q pq n2 (by simpa using n3) p pP d
  have p398581 : 398581∈Q := F.2.2.2.2.2.2.1 398581 (by norm_num) (by decide) (by decide) (by decide)
  have p17 := down (q:=17) p398581 (by norm_num) (by decide) (by decide) (by decide)
  have p19 := down (q:=19) p398581 (by norm_num) (by decide) (by decide) (by decide)
  have p617 := down (q:=617) p398581 (by norm_num) (by decide) (by decide) (by decide)
  have p5 := down (q:=5) p19 (by norm_num) (by decide) (by decide) (by decide)
  have p103 := down (q:=103) p617 (by norm_num) (by decide) (by decide) (by decide)
  have p13 := down (q:=13) p103 (by norm_num) (by decide) (by decide) (by decide)
  have p7 := down (q:=7) p13 (by norm_num) (by decide) (by decide) (by decide)
  let I : Finset ℕ := {5,7,13,17,19,103,617,398581}
  let P := Q \ I
  have sub : I ⊆ Q := by simp [I,insert_subset_iff,p398581,p17,p19,p617,p5,p103,p13,p7]
  have balance : (2^a+1)*32768*(∏q∈P,(q+1)) = 2^(a+1)*19683*∏q∈P,q := by
    rw [←prod_sdiff (f:=fun p : ℕ => p+1) sub,←prod_sdiff (f:=fun p : ℕ => p) sub] at E
    change (2^a+1)*(1+3^13)*((∏q∈P,(q+1))*(∏q∈I,(q+1))) =
      2^(a+1)*3^13*((∏q∈P,q)*(∏q∈I,q)) at E
    have va : (∏q∈I,(q+1))=6197424864583680 := by decide +kernel
    have vb : (∏q∈I,q)=3722655948517415 := by decide +kernel
    rw [va,vb] at E
    apply Nat.eq_of_mul_eq_mul_left (n:=301535131829910615) (by decide)
    linear_combination E
  refine ⟨P,?_,balance⟩
  intro p h
  obtain ⟨hQ,hI⟩ := mem_sdiff.mp h
  have pr := hp p hQ
  have pg := pr.1.two_le
  have p3 : p≠3 := by simpa using (mem_filter.mp hQ).2
  exact ⟨pr.1,by omega,hI⟩

end ZComponents

/-! Partition the prime successors according to two factors of the external source. -/
namespace ZComponents
open Finset

theorem partition_source_u4 (P : Finset ℕ) (F G M : ℕ)
    (pr : ∀p∈P,p.Prime ∧ 3<p)
    (eq : F*G*(∏p∈P,(p+1))=M*(∏p∈P,p)) :
    ∃ L R : Finset ℕ, Disjoint L R ∧ L∪R=P ∧ ∃ C D : ℕ, C*D=M ∧
      F*(∏p∈L,(p+1))=C*(∏p∈L,p) ∧ G*(∏p∈R,(p+1))=D*(∏p∈R,p) := by
  classical
  induction P using Finset.strongInduction generalizing F G with
  | H P ih =>
    by_cases ne : P.Nonempty
    · let p := P.max' ne
      have pm : p∈P := P.max'_mem _
      have prime := (pr p pm).1
      have positive := prime.pos
      have last (q) (hq:q∈P) := P.le_max' q hq
      have ndiv (q) (hq:q∈P) : ¬p∣q+1 := by
        intro d
        have le := Nat.le_of_dvd (Nat.succ_pos q) d
        have lq := last q hq
        by_cases same : p=q
        · subst q
          have un := (Nat.dvd_add_right (dvd_refl p)).mp d
          exact prime.not_dvd_one un
        · have qp : q+1=p := by omega
          have po := prime.odd_of_ne_two (by have := (pr p pm).2; omega)
          have qo := (pr q hq).1.odd_of_ne_two (by have := (pr q hq).2; omega)
          obtain ⟨_,py⟩ := po
          obtain ⟨_,qy⟩ := qo
          omega
      have rhs : p∣M*(∏q∈P,q) := (dvd_prod_of_mem (fun q : ℕ=>q) pm).trans (dvd_mul_left _ _)
      rw [←eq] at rhs
      have fg : p∣F ∨ p∣G := by
        rcases prime.dvd_mul.mp rhs with h|h
        · exact prime.dvd_mul.mp h
        · obtain ⟨q,hq,d⟩ := (prime.prime.dvd_finsetProd_iff _).mp h
          exact (ndiv q hq d).elim
      let T := P.erase p
      have smaller : T ⊂ P := erase_ssubset pm
      have sub (q) (hq:q∈T) := pr q (mem_of_mem_erase hq)
      rw [←mul_prod_erase P (fun q:ℕ=>q+1) pm,←mul_prod_erase P (fun q:ℕ=>q) pm] at eq
      rcases fg with ⟨f,hf⟩|⟨g,hg⟩
      · have next : (f*(p+1))*G*(∏q∈T,(q+1))=M*(∏q∈T,q) := by
          apply Nat.eq_of_mul_eq_mul_left positive
          dsimp [T]
          rw [hf] at eq
          linear_combination eq
        obtain ⟨L,R,dis,un,C,D,cd,left,right⟩ := ih T smaller (f*(p+1)) G sub next
        have outside : p∉L∪R := by rw [un]; exact notMem_erase _ _
        have l : p∉L := fun h=>outside (mem_union_left _ h)
        have r : p∉R := fun h=>outside (mem_union_right _ h)
        refine ⟨insert p L,R,Finset.disjoint_insert_left.mpr ⟨r,dis⟩,?_,C,D,cd,?_,right⟩
        · rw [insert_union,un,insert_erase pm]
        · rw [prod_insert l,prod_insert l,hf]
          linear_combination p*left
      · have next : F*(g*(p+1))*(∏q∈T,(q+1))=M*(∏q∈T,q) := by
          apply Nat.eq_of_mul_eq_mul_left positive
          dsimp [T]
          rw [hg] at eq
          linear_combination eq
        obtain ⟨L,R,dis,un,C,D,cd,left,right⟩ := ih T smaller F (g*(p+1)) sub next
        have outside : p∉L∪R := by rw [un]; exact notMem_erase _ _
        have l : p∉L := fun h=>outside (mem_union_left _ h)
        have r : p∉R := fun h=>outside (mem_union_right _ h)
        refine ⟨L,insert p R,Finset.disjoint_insert_right.mpr ⟨l,dis⟩,?_,C,D,cd,left,?_⟩
        · rw [union_insert,un,insert_erase pm]
        · rw [prod_insert r,prod_insert r,hg]
          linear_combination p*right
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      subst P
      exact ⟨∅,∅,by simp,by simp,F,G,by simpa using eq,by simp,by simp⟩

end ZComponents

/-! Charge and successor bounds for a component of an arbitrary external source. -/
namespace ZComponents
open Finset ZFrontier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem comp_budget_u4 {F m c D : ℕ} {P X T : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q)
    (E : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (sub : T⊆P) (term : ∀y∈T,∀q∈P,¬q∣y+1) : (∏y∈T,oddShift_u4 y)∣3^c*(∏f∈X,f) := by
  let v := ∏y∈T,oddShift_u4 y
  have divshift (y : ℕ) : oddShift_u4 y ∣ y+1 := Nat.ordCompl_dvd _ _
  have h : v ∣ ∏q∈P,(q+1) :=
    (Finset.prod_dvd_prod_of_dvd oddShift_u4 (fun q => q+1) (fun i _ => divshift i)).trans
      (Finset.prod_dvd_prod_of_subset _ _ (fun q => q+1) sub)
  have d := h.trans (dvd_mul_left (∏q∈P,(q+1)) (F*D))
  rw [E] at d
  have cop2 : v.Coprime 2 := by
    apply Nat.coprime_prod_left_iff.mpr
    intro y _
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero y))).symm
  have copq (q) (hq:q∈P) : v.Coprime q := by
    apply Nat.coprime_prod_left_iff.mpr
    intro y hy
    exact (((pr q hq).1.coprime_iff_not_dvd).mpr
      (fun d=>term y hy q hq (d.trans (divshift y)))).symm
  exact (cop2.pow_right m).dvd_of_dvd_mul_left ((Nat.coprime_prod_right_iff.mpr copq).dvd_of_dvd_mul_right d)

theorem component_step_u4 {F m c D p k j : ℕ} {P X U : Finset ℕ}
    (hp : p∈P) (newp : p∉X) (sub : U⊆X) (budget : j≤c)
    (pos : ∀q∈X,0<q) (shape_u4 : p+1=2^k*3^j*(∏q∈U,q))
    (E : F*D*(∏q∈P,(q+1)) = 2^m*(3^c*(∏f∈X,f))*(∏q∈P,q)) :
    let X' := insert p (X \ U)
    F*(D*2^k)*(∏q∈P.erase p,(q+1)) =
      2^m*(3^(c-j)*(∏f∈X',f))*(∏q∈P.erase p,q) := by
  classical
  intro X'
  have fresh : p∉X \ U := fun h => newp (Finset.mem_sdiff.mp h).1
  have prodX : (∏f∈X',f)=p*∏f∈X \ U,f := Finset.prod_insert fresh
  have expo : 3^c = 3^j*3^(c-j) := by
    rw [←pow_add]; congr 1; omega
  rw [←Finset.mul_prod_erase P (fun q=>q+1) hp,←Finset.mul_prod_erase P (fun q=>q) hp,
      shape_u4,expo,←Finset.prod_sdiff (f:=fun q=>q) sub] at E
  have denpos : 0 < 3^j * (∏q∈U,q) := Nat.mul_pos (by positivity)
    (Finset.prod_pos (fun q h => pos q (sub h)))
  rw [prodX]
  apply Nat.eq_of_mul_eq_mul_left denpos
  linear_combination E

theorem component_coordinates_u4 {F m c D y H : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (balance : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (hy : y∈P) (terminal : ∀q∈P,¬q∣y+1) (small : y≤H) :
    let j := (oddShift_u4 y).factorization 3
    let U := X.filter (fun f=>f∣oddShift_u4 y)
    ∃ k : ℕ,1≤k ∧ k≤(H+1).log2 ∧ j≤c ∧ U∈X.powerset ∧
      y+1=2^k*3^j*(∏f∈U,f) := by
  classical
  dsimp only
  have sub : ({y}:Finset ℕ)⊆P := singleton_subset_iff.mpr hy
  have mass := comp_budget_u4 pr balance sub (fun q hq => (mem_singleton.mp hq) ▸ terminal)
  have rd : oddShift_u4 y ∣ 3^c*(∏f∈X,f) := by simpa using mass
  have op := (pr y hy).1.odd_of_ne_two (by have := (pr y hy).2; omega)
  have even : 2∣y+1 := by obtain ⟨t,ht⟩ := op; omega
  obtain ⟨k,j,kpos,jbound,shape_u4⟩ := step_shape_u4 px x2 x3 even rd
  let U := X.filter (fun f=>f∣y+1)
  have form : y+1=2^k*(3^j*(∏f∈U,f)) := by simpa [U,mul_assoc] using shape_u4
  have noPower (t) (ht:t.Prime) (missing:t∉X) : ¬t∣∏f∈U,f := by
    intro d
    obtain ⟨f,hf,df⟩ := (ht.prime.dvd_finsetProd_iff _).mp d
    have fx := (mem_filter.mp hf).1
    exact missing (((Nat.prime_dvd_prime_iff_eq ht (px f fx)).mp df) ▸ fx)
  have odd : ¬2∣3^j*(∏f∈U,f) := fun d => (Nat.prime_two.dvd_mul.mp d).elim
    (fun h => (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow h)) (noPower 2 Nat.prime_two x2)
  have om : oddShift_u4 y = 3^j*(∏f∈U,f) := by
    unfold oddShift_u4
    rw [form]
    exact Nat.ordCompl_pow_mul_of_not_dvd k Nat.prime_two odd
  have unz : (∏f∈U,f)≠0 := prod_ne_zero_iff.mpr (fun f hf => (px f (mem_filter.mp hf).1).ne_zero)
  have jm : (oddShift_u4 y).factorization 3=j := by
    rw [om,Nat.factorization_mul (by positivity) unz,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (noPower 3 Nat.prime_three x3)]
    simp [Nat.factorization_pow,Nat.prime_three.factorization_self]
  have um : X.filter (fun f=>f∣oddShift_u4 y) = U := by
    ext f
    simp only [U,mem_filter]
    constructor
    · rintro ⟨fx,fd⟩
      exact ⟨fx,fd.trans (Nat.ordCompl_dvd _ _)⟩
    · rintro ⟨fx,fd⟩
      have cp : f.Coprime 2 := (Nat.coprime_primes (px f fx) Nat.prime_two).mpr (fun e=>x2 (e ▸ fx))
      rw [form] at fd
      exact ⟨fx,om ▸ (cp.pow_right k).dvd_of_dvd_mul_left fd⟩
  have posR : 0<3^j*(∏f∈U,f) := Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero unz)
  have l : 2^k≤H+1 := (Nat.le_mul_of_pos_right _ posR).trans (form ▸ (by omega : y+1≤H+1))
  rw [jm,um]
  exact ⟨k,kpos,(Nat.le_log2 (by omega)).mpr l,jbound,mem_powerset.mpr (filter_subset _ _),
    by simpa [mul_assoc] using form⟩

theorem component_price_u4 {F m c D lo H y : ℕ} {P X : Finset ℕ}
    {rate cut : ℚ} {price : ℕ→ℚ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime) (x2 : 2∉X) (x3 : 3∉X)
    (balance : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (cut0 : 0≤cut) (cr : cut≤rate) (cp : ∀f∈X,cut≤price f)
    (tail : ∀q:ℕ,H<q → 2/((q:ℚ)-1)≤cut)
    (finite : ∀ k : Fin ((H+1).log2+1),∀j : Fin (c+1),∀U∈X.powerset,
      let q := 2^(k:ℕ)*3^(j:ℕ)*(∏f∈U,f)-1
      1≤(k:ℕ) → lo≤q → q≤H → q.Prime → (j:ℕ)≠0 ∨ U.Nonempty →
        2/((q:ℚ)-1) ≤ (j.val:ℚ)*rate + ∑f∈U,price f)
    (hy : y∈P) (terminal : ∀q∈P,¬q∣y+1)
    (nonM : ¬∃k:ℕ,y+1=2^k) (floorY : lo≤y) :
    2/((y:ℚ)-1) ≤ ((oddShift_u4 y).factorization 3:ℚ)*rate +
      ∑f∈X.filter (fun f=>f∣oddShift_u4 y),price f := by
  classical
  let U := X.filter (fun f=>f∣oddShift_u4 y)
  let j := (oddShift_u4 y).factorization 3
  have st : ({y}:Finset ℕ)⊆P := singleton_subset_iff.mpr hy
  have ledger := comp_budget_u4 pr balance st (fun q hq => (mem_singleton.mp hq) ▸ terminal)
  have used := terminal_spends_u4 px nonM (by simpa using ledger)
  by_cases small : y≤H
  · obtain ⟨k,kg,kH,jc,us,sh⟩ := component_coordinates_u4 pr px x2 x3 balance hy terminal small
    have z : 2^k*3^j*(∏f∈U,f)-1=y := by change y+1=2^k*3^j*(∏f∈U,f) at sh; omega
    have check := finite ⟨k,by omega⟩ ⟨j,Nat.lt_succ_of_le jc⟩ U us
    dsimp only at check
    rw [z] at check
    apply check kg floorY small (pr y hy).1
    rcases used with h|⟨f,hf,d⟩
    · exact Or.inl (Nat.ne_of_gt h)
    · exact Or.inr ⟨f,mem_filter.mpr ⟨hf,d⟩⟩
  · have r0 := cut0.trans cr
    have prices (f) (hf:f∈U) : 0≤price f := cut0.trans (cp f (mem_filter.mp hf).1)
    have sum0 : 0≤∑f∈U,price f := sum_nonneg prices
    apply (tail y (by omega)).trans
    rcases used with h|⟨f,hf,df⟩
    · have hj : (1:ℚ)≤(j:ℚ) := by exact_mod_cast h
      have large := mul_le_mul_of_nonneg_right hj r0
      change cut ≤ (j:ℚ)*rate+∑f∈U,price f
      linarith
    · have hfU : f∈U := mem_filter.mpr ⟨hf,df⟩
      have large := Finset.single_le_sum prices hfU
      have jpos : 0≤(j:ℚ)*rate := mul_nonneg (by positivity) r0
      change cut ≤ (j:ℚ)*rate+∑f∈U,price f
      linarith [cp f hf]

theorem component_gap_u4 {F m D c : ℕ} {P X : Finset ℕ}
    (pr : ∀q∈P,q.Prime ∧ 3<q) (px : ∀f∈X,f.Prime)
    (apart : ∀q∈P,q∉X)
    (E : F*D*(∏q∈P,(q+1))=2^m*(3^c*(∏f∈X,f))*(∏q∈P,q))
    (closeF : (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m)
    (below : (D:ℚ)/(3^c*(∏f∈X,f):ℕ) ≤ 1) :
    ∃ L : Finset ℕ, L⊆P ∧ (∀q∈L,∀r∈P,¬r∣q+1) ∧
      1-(D:ℚ)/(3^c*(∏f∈X,f):ℕ)-2/(2:ℚ)^100 ≤ ∑q∈L,2/((q:ℚ)-1) := by
  let K := 3^c*(∏f∈X,f)
  let N := insert 2 (insert 3 X)
  have kn : 0<K := Nat.mul_pos (by positivity) (prod_pos fun f hf=>(px f hf).pos)
  have kq : (0:ℚ)<K := by exact_mod_cast kn
  have pw : (0:ℚ)<(2:ℚ)^m := by positivity
  have pp (q) (hq:q∈P) : q.Prime ∧ q≠2 := ⟨(pr q hq).1,by have := (pr q hq).2; omega⟩
  have kpr (p : ℕ) (hp:p.Prime) (dvd:p∣2^m*K) : p∈N := by
    rcases hp.dvd_mul.mp dvd with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow d)))
    apply mem_insert_of_mem
    rcases hp.dvd_mul.mp d with d|d
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow d)))
    · obtain ⟨f,hf,df⟩ := (hp.prime.dvd_finsetProd_iff _).mp d
      exact mem_insert_of_mem (((Nat.prime_dvd_prime_iff_eq hp (px f hf)).mp df) ▸ hf)
  have doubling : (2^0+1)*(F*D)*(∏q∈P,(q+1))=2^(0+1)*(2^m*K)*(∏q∈P,q) := by
    change F*D*(∏q∈P,(q+1))=2^m*K*(∏q∈P,q) at E
    simpa [mul_assoc] using congrArg (fun t : ℕ=>2*t) E
  let weight := fun q:ℕ=>((q:ℚ)+1)/((q:ℚ)-1)
  obtain ⟨L,lp,leaf,lower⟩ := master_gen (m:=0) pp kpr (Nat.mul_pos (by positivity) kn) doubling weight
    (fun q hq=>⟨one_add_le_B (pr q hq).1.two_le, le_rfl⟩) (fun _ _ _ _ _ _ bad=> (bad rfl).elim)
  refine ⟨L,lp,?_,?_⟩
  · intro q hq r hr d
    have rh := leaf q hq r (pp r hr).1 (pp r hr).2 d
    rcases mem_insert.mp rh with e|h
    · exact (pp r hr).2 e
    · rcases mem_insert.mp h with e|h
      · have := (pr r hr).2; omega
      · exact apart r hr h
  have hw q (hq:q∈L) : 1 ≤ weight q := by
    have v := one_add_le_B (pr q (lp hq)).1.two_le
    dsimp [weight]; linarith [show 0≤1/(q:ℚ) by positivity]
  let x := ((F:ℚ)*D)/((2:ℚ)^m*K)
  have xx : 0≤x := by dsimp [x]; positivity
  have chain : 1 ≤ x*(∏q∈L,weight q) := by
    push_cast at lower
    norm_num at lower
    dsimp [x]; linarith only [lower]
  have sumB := gap_of_prod_u4 hw xx chain
  have rate : x ≤ (D:ℚ)/K+2/(2:ℚ)^100 := by
    change (D:ℚ)/K ≤ 1 at below
    have err := mul_le_mul_of_nonneg_left below (by norm_num : 0≤2/(2:ℚ)^100)
    have fbound := (div_le_iff₀ pw).mpr closeF
    calc x = ((F:ℚ)/(2:ℚ)^m)*((D:ℚ)/K) := by dsimp [x]; ring
         _ ≤ (1+2/(2:ℚ)^100)*((D:ℚ)/K) := mul_le_mul_of_nonneg_right fbound (by positivity)
         _ ≤ _ := by linarith only [err]
  have sumEq : (∑q∈L,(weight q-1)) = ∑q∈L,2/((q:ℚ)-1) := by
    apply sum_congr rfl
    intro q hq
    have gt : (3:ℚ)<q := by exact_mod_cast (pr q (lp hq)).2
    dsimp [weight]; field_simp [show (q:ℚ)-1≠0 by linarith]; ring
  rw [sumEq] at sumB
  change 1-(D:ℚ)/K-2/(2:ℚ)^100≤_
  linarith

end ZComponents

/-! A finite certificate for components with a prescribed supply of threes. -/
namespace ZComponents
open Finset ZFrontier

structure Key_u4 where
  b : ℕ
  c : ℕ
  D : ℕ
  X : Finset ℕ
  deriving DecidableEq

structure Realizes_u4 (t : Key_u4) where
  F : ℕ
  m : ℕ
  P : Finset ℕ
  source_pos : 0<F
  lo : (2:ℚ)^m ≤ (1+1/(2:ℚ)^100)*F
  hi : (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^m
  pr : ∀q∈P,q.Prime ∧ 3<q ∧ t.b<q ∧ q∉({5,7,13,17,19,103,617,398581}:Finset ℕ)
  ends : ∀f∈t.X,f.Prime ∧ 3<f ∧ f≤t.b
  balance : F*t.D*(∏q∈P,(q+1))=2^m*(3^t.c*(∏f∈t.X,f))*(∏q∈P,q)

abbrev Impossible_u4 (t : Key_u4) := Realizes_u4 t → False
def shape_u4 (k j : ℕ) (U : Finset ℕ) := 2^k*3^j*(∏f∈U,f)-1
def child_u4 (t : Key_u4) (k j : ℕ) (U : Finset ℕ) : Key_u4 :=
  let y:=shape_u4 k j U
  ⟨y,t.c-j,t.D*2^k,insert y (t.X \ U)⟩

def sameKey_u4 (s t : Key_u4) : Bool :=
  s.b == t.b && s.c == t.c && s.D == t.D && decide (s.X=t.X)

theorem sameKey_iff_u4 {s t : Key_u4} : sameKey_u4 s t=true ↔ s=t := by
  cases s; cases t
  simp [sameKey_u4,and_assoc]

theorem abundant_u4 (t : Key_u4) (num : (1+1/(2:ℚ)^100)*(3^t.c*(∏f∈t.X,f):ℕ)<t.D) : Impossible_u4 t := by
  intro r
  let K:=3^t.c*(∏f∈t.X,f)
  have pp : 0<∏q∈r.P,q := prod_pos (fun q h=>(r.pr q h).1.pos)
  have lifts : (∏q∈r.P,q)≤∏q∈r.P,(q+1) := prod_le_prod' (fun _ _ => Nat.le_succ _)
  have h : r.F*t.D≤2^r.m*K := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ lifts).trans_eq r.balance) pp
  have hq : (r.F:ℚ)*t.D≤(2:ℚ)^r.m*K := by exact_mod_cast h
  have upper := mul_le_mul_of_nonneg_right r.lo (show (0:ℚ)≤K by positivity)
  have pos : (0:ℚ)<r.F := by exact_mod_cast r.source_pos
  change (1+1/(2:ℚ)^100)*(K:ℚ)<t.D at num
  nlinarith only [hq,upper,mul_pos pos (sub_pos.mpr num)]

structure Data_u4 where
  z : ℕ
  H : ℕ
  e : ℕ
  rate : ℚ
  cost : ℕ→ℚ

def PriceOK_u4 (t : Key_u4) (h : Data_u4) : Prop :=
  2≤h.H ∧ 2≤h.e ∧ (t.D:ℚ)/(3^t.c*(∏f∈t.X,f):ℕ)≤1 ∧
  2/((h.H:ℚ)-1)≤h.rate ∧ (∀f∈t.X,2/((h.H:ℚ)-1)≤h.cost f) ∧
  (∀k : Fin h.e,let q:=2^k.val-1; q<h.z ∨ q∈({5,7,13,17,19,103,617,398581}:Finset ℕ) ∨ ZSearch.possiblePrime_u4 q=false) ∧
  8/(3*((2:ℚ)^h.e-2))+((t.c:ℚ)*h.rate+∑f∈t.X,h.cost f)<
   1-(t.D:ℚ)/(3^t.c*(∏f∈t.X,f):ℕ)-2/(2:ℚ)^100

def Table_u4 (t : Key_u4) (h : Data_u4) : Prop :=
  ∀k : Fin ((h.H+1).log2+1), ∀j : Fin (t.c+1), ∀U∈t.X.powerset,
    let q:=shape_u4 k j U
    1≤k.val → h.z≤q → q≤h.H → j.val≠0 ∨ U.Nonempty →
    (2/((q:ℚ)-1) ≤ (j.val:ℚ)*h.rate+∑f∈U,h.cost f) ∨ ZSearch.possiblePrime_u4 q=false

def Edges_u4 (t : Key_u4) (z : ℕ) (kids : List Key_u4) : Prop :=
  ∀k : Fin ((z+1).log2+1),∀j : Fin (t.c+1),∀U∈t.X.powerset,
    let y:=shape_u4 k j U
    1≤k.val → t.b<y → y<z → y∉({5,7,13,17,19,103,617,398581}:Finset ℕ) →
    kids.any (sameKey_u4 (child_u4 t k j U))=true ∨ ZSearch.possiblePrime_u4 y=false

set_option synthInstance.maxSize 1024 in
instance (t : Key_u4) (h : Data_u4) : Decidable (PriceOK_u4 t h) := by unfold PriceOK_u4; infer_instance
instance (t : Key_u4) (h : Data_u4) : Decidable (Table_u4 t h) := by unfold Table_u4; infer_instance
instance (t : Key_u4) (z : ℕ) (xs : List Key_u4) : Decidable (Edges_u4 t z xs) := by unfold Edges_u4; infer_instance

theorem price_cut_u4 {t : Key_u4} {h : Data_u4} (ok : PriceOK_u4 t h) (table : Table_u4 t h)
    (r : Realizes_u4 t) (allBig : ∀q∈r.P,h.z≤q) : False := by
  classical
  obtain ⟨Hmin,he,below,cr,cp,mt,close⟩:=ok
  have pr (q) (hq:q∈r.P) := And.intro (r.pr q hq).1 (r.pr q hq).2.1
  have px (f) (hf:f∈t.X) := (r.ends f hf).1
  have x2 : 2∉t.X := fun h=> (by decide : ¬3<2) (r.ends 2 h).2.1
  have x3 : 3∉t.X := fun h=> (lt_irrefl _) (r.ends 3 h).2.1
  have apart (q) (hq:q∈r.P) (xin:q∈t.X) := (Nat.not_le_of_lt (r.pr q hq).2.2.1) (r.ends q xin).2.2
  obtain ⟨L,sub,term,gap⟩ := component_gap_u4 pr px apart r.balance r.hi below
  have pos : 0<(h.H:ℚ)-1 := by
    have : (2:ℚ)≤h.H := by exact_mod_cast Hmin
    linarith
  have cb : 0≤2/((h.H:ℚ)-1) := by positivity
  have cover (y) (hy:y∈r.P) (trm:∀q∈r.P,¬q∣y+1) (nm : ¬∃k:ℕ,y+1=2^k) :
      2/((y:ℚ)-1) ≤ ((oddShift_u4 y).factorization 3:ℚ)*h.rate+∑f∈t.X.filter (fun f=>f∣oddShift_u4 y),h.cost f := by
    apply component_price_u4 (H:=h.H) pr px x2 x3 r.balance cb cr cp _ _ hy trm nm (allBig y hy)
    · intro q hq
      have qt : (h.H:ℚ)<q := by exact_mod_cast hq
      rw [div_le_div_iff₀ (by linarith : 0<(q:ℚ)-1) pos]; linarith
    · intro k j U hu
      dsimp only
      intro kp lo hi prime used
      rcases table k j U hu kp lo hi used with good|bad
      · exact good
      · exact False.elim (Bool.noConfusion (bad.symm.trans (ZSearch.prime_passes_u4 prime)))
  have expFloor (q) (hq:q∈r.P) (k:ℕ) (eq:q+1=2^k) : h.e≤k := by
    by_contra! less
    have test := mt ⟨k,less⟩
    dsimp only at test
    rw [show 2^k-1=q by omega] at test
    rcases test with a|a|a
    · exact (Nat.not_lt_of_ge (allBig q hq)) a
    · exact (r.pr q hq).2.2.2 a
    · exact Bool.noConfusion (a.symm.trans (ZSearch.prime_passes_u4 (pr q hq).1))
  let M := L.filter (fun q=>∃k:ℕ,q+1=2^k)
  let T := L.filter (fun q=>¬∃k:ℕ,q+1=2^k)
  have ot (q) (hq:q∈T) := (mem_filter.mp hq : q∈L ∧ ¬∃ k:ℕ,q+1=2^k)
  have tsub : T⊆r.P := fun q hq=>sub (ot q hq).1
  have nz (q) (_:q∈T) : oddShift_u4 q≠0 := fun z =>
    (Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero q)) (by change 2∣oddShift_u4 q; rw [z]; exact dvd_zero _)
  obtain ⟨charge,one⟩ := allocation_u4 nz px x3 (comp_budget_u4 pr r.balance tsub (fun y hy=>term y (ot y hy).1))
  let W := fun q : ℕ=>2/((q:ℚ)-1)
  have tB : (∑q∈T,W q) ≤ (t.c:ℚ)*h.rate+∑f∈t.X,h.cost f := by
    apply price_bound_u4 (cb.trans cr) (fun f hf=>cb.trans (cp f hf)) (fun q _=>filter_subset _ t.X)
      (fun f hf q hq s hs dq ds=>one f hf q hq s hs (mem_filter.mp dq).2 (mem_filter.mp ds).2) charge
    intro q hq
    exact cover q (tsub hq) (term q (ot q hq).1) (ot q hq).2
  have mB : (∑q∈M,W q) ≤ 8/(3*((2:ℚ)^h.e-2)) := by
    apply mersenne_excess_sum_u4 he
    intro q hq
    obtain ⟨qo,k,eq⟩ := mem_filter.mp hq
    have qP := sub qo
    have qp := (pr q qP).1
    have big := (pr q qP).2
    have primeK := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k)
      (by rintro rfl; norm_num at eq; omega) (by convert qp using 1; omega)).2
    have nk2 : k≠2 := by rintro rfl; norm_num at eq; omega
    exact ⟨k,expFloor q qP k eq,primeK.mod_two_eq_one_iff_ne_two.mpr nk2,eq⟩
  have split : (∑q∈M,W q)+(∑q∈T,W q) = ∑q∈L,W q := sum_filter_add_sum_filter_not _ _ _
  change _ ≤ ∑q∈L,W q at gap
  linarith only [gap,close,split,tB,mB]

theorem certify_u4 {t : Key_u4} {h : Data_u4} {kids : List Key_u4}
    (ok : PriceOK_u4 t h) (tab : Table_u4 t h) (edges : Edges_u4 t h.z kids)
    (children : ∀k∈kids, Impossible_u4 k) : Impossible_u4 t := by
  intro r
  by_cases big : ∀q∈r.P,h.z≤q
  · exact price_cut_u4 ok tab r big
  push_neg at big
  obtain ⟨q,hq,smallq⟩:=big
  let p:=r.P.min' ⟨q,hq⟩
  have pm : p∈r.P := r.P.min'_mem _
  have least (v) (hv:v∈r.P) : p≤v := r.P.min'_le v hv
  have small := (least q hq).trans_lt smallq
  have pr (v) (hv:v∈r.P) := And.intro (r.pr v hv).1 (r.pr v hv).2.1
  have px (f) (hf:f∈t.X) := (r.ends f hf).1
  have x2 : 2∉t.X := fun h=> (by decide : ¬3<2) (r.ends 2 h).2.1
  have x3 : 3∉t.X := fun h=> (lt_irrefl _) (r.ends 3 h).2.1
  obtain ⟨k,kp,kz,jc,us,sh⟩ := component_coordinates_u4 pr px x2 x3 r.balance pm
    (least_has_no_child_u4 pr pm least) (Nat.le_of_lt small)
  let U:=t.X.filter (fun f=>f∣oddShift_u4 p)
  let j:=(oddShift_u4 p).factorization 3
  have y : shape_u4 k j U=p := by unfold shape_u4; change p+1=2^k*3^j*(∏f∈U,f) at sh; rw [←sh]; omega
  obtain good|bad := edges ⟨k,Nat.lt_succ_of_le kz⟩ ⟨j,Nat.lt_succ_of_le jc⟩ U us kp
    (y ▸ (r.pr p pm).2.2.1) (y ▸ small) (y ▸ (r.pr p pm).2.2.2)
  · obtain ⟨v,hv,qv⟩:=List.any_eq_true.mp good
    have member : child_u4 t k j U∈kids := (sameKey_iff_u4.mp qv) ▸ hv
    apply children _ member
    change Realizes_u4 ⟨shape_u4 k j U,t.c-j,t.D*2^k,insert (shape_u4 k j U) (t.X \ U)⟩
    rw [y]
    have gt := (r.pr p pm).2.2.1
    have fresh : p∉t.X := fun h => (Nat.not_le_of_lt gt) (r.ends p h).2.2
    refine ⟨r.F,r.m,r.P.erase p,r.source_pos,r.lo,r.hi,?_,?_,?_⟩
    · intro f hf
      have hh := r.pr f (mem_of_mem_erase hf)
      exact ⟨hh.1,hh.2.1,lt_of_le_of_ne (least f (mem_of_mem_erase hf)) (ne_of_mem_erase hf).symm,hh.2.2.2⟩
    · intro f hf
      rcases mem_insert.mp hf with rfl|h
      · exact ⟨(pr p pm).1,(pr p pm).2,le_rfl⟩
      · have hh:=r.ends f (mem_sdiff.mp h).1
        exact ⟨hh.1,hh.2.1,hh.2.2.trans gt.le⟩
    · exact component_step_u4 pm fresh (mem_powerset.mp us) jc (fun f hf=>(px f hf).pos) sh r.balance
  · exact Bool.noConfusion (bad.symm.trans (ZSearch.prime_passes_u4 (y ▸ (pr p pm).1)))

end ZComponents

/-! A complementary component with zero ternary charge. -/
namespace ZComponents
open Finset ZFrontier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem no_zero_complement_u4 {T G Y : ℕ} {P : Finset ℕ}
    (large : 6≤T) (composite : ¬(T+1).Prime)
    (big : 2^T≤Y) (factor : (2^T+1)*G=2^T*Y+1)
    (pr : ∀q∈P,q.Prime ∧ 3<q) (power : ∃v : ℕ, Y=2^v)
    (balance : G*(∏q∈P,(q+1))=Y*(∏q∈P,q)) : False := by
  let Z : ℕ := 2^T
  change (Z+1)*G=Z*Y+1 at factor
  change Z≤Y at big
  have z4 : 4≤Z := (by decide : 4≤2^6).trans (Nat.pow_le_pow_right (by decide) large)
  have yp : 0<Y := by omega
  have gy : G≤Y := by nlinarith only [factor,big,z4]
  have zy : Z*(Y-G)<G := by
    have diff : Y-G+G=Y := Nat.sub_add_cancel gy
    nlinarith only [factor,congrArg (Z*·) diff]
  have floorP (q) (hq:q∈P) : Z<q := by
    have product : 0<∏p∈P.erase q,p := prod_pos (fun p hp=>(pr p (mem_of_mem_erase hp)).1.pos)
    have inc : (∏p∈P.erase q,p)≤∏p∈P.erase q,(p+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
    have eq:=balance
    rw [←mul_prod_erase P (fun p=>p+1) hq,←mul_prod_erase P (fun p=>p) hq] at eq
    have qineq : (G*(q+1))*(∏p∈P.erase q,p)≤(Y*q)*(∏p∈P.erase q,p) := by
      have step:=Nat.mul_le_mul_left (G*(q+1)) inc
      simpa only [mul_assoc] using step.trans_eq (by simpa only [mul_assoc] using eq)
    have qb:=Nat.le_of_mul_le_mul_right qineq product
    by_contra! no
    have d : Y-G+G=Y := Nat.sub_add_cancel gy
    nlinarith only [zy,qb,congrArg (·*q) d,Nat.mul_le_mul_right (Y-G) no]
  have pp (q) (hq:q∈P) : q.Prime ∧ q≠2 := ⟨(pr q hq).1,by have := (pr q hq).2; omega⟩
  have only2 (q : ℕ) (pq:q.Prime) (d:q∣Y) : q∈({2}:Finset ℕ) := by
    obtain ⟨v,hv⟩:=power
    rw [hv] at d
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow d))
  have twice : (2^0+1)*G*(∏p∈P,(p+1))=2^(0+1)*Y*(∏p∈P,p) := by
    simpa [mul_assoc] using congrArg (fun t : ℕ=>2*t) balance
  let W:=fun q:ℕ=>((q:ℚ)+1)/((q:ℚ)-1)
  obtain ⟨L,sub,leaf,low⟩:=master_gen (m:=0) pp only2 yp twice W
    (fun q h=>⟨one_add_le_B (pr q h).1.two_le,le_rfl⟩) (fun _ _ _ _ _ _ bad=>(bad rfl).elim)
  have allM (q) (hq:q∈L) : ∃k:ℕ,T+2≤k ∧ k%2=1 ∧ q+1=2^k := by
    have fac (p : ℕ) (hp:p.Prime) (d:p∣q+1) : p=2 := by
      by_contra no
      exact no (mem_singleton.mp (leaf q hq p hp no d))
    let k := (q+1).primeFactorsList.length
    have eq : q+1=2^k := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q) (fun hp hd=>fac _ hp hd)
    have qprime := (pr q (sub hq)).1
    have qbig := (pr q (sub hq)).2
    have pk := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k)
      (by intro e; rw [e] at eq; norm_num at eq; omega) (by convert qprime using 1; omega)).2
    have kodd := pk.mod_two_eq_one_iff_ne_two.mpr (by intro e; rw [e] at eq; norm_num at eq; omega)
    have kt : T<k := by
      by_contra! no
      have le := Nat.pow_le_pow_right (by decide : 0<2) no
      have lt := floorP q (sub hq)
      change 2^T<q at lt; omega
    have ne : k≠T+1 := fun e=>composite (e ▸ pk)
    exact ⟨k,by omega,kodd,eq⟩
  have tail := mersenne_excess_sum_u4 (by omega : 2≤T+2) allM
  have wt (q) (hq:q∈L) : 1≤W q := by
    have := one_add_le_B (pr q (sub hq)).1.two_le
    dsimp [W]; linarith [show 0≤1/(q:ℚ) by positivity]
  have rhs : 1≤((G:ℚ)/Y)*(∏q∈L,W q) := by norm_num at low; linarith only [low]
  have gap:=gap_of_prod_u4 wt (show (0:ℚ)≤(G:ℚ)/Y by positivity) rhs
  have mass : (∑q∈L,(W q-1))=∑q∈L,2/((q:ℚ)-1) := by
    apply sum_congr rfl; intro q hq
    have gt : (3:ℚ)<q := by exact_mod_cast (pr q (sub hq)).2
    dsimp [W]; field_simp [show (q:ℚ)-1≠0 by linarith]; ring
  rw [mass] at gap
  have zp : (0:ℚ)<Z := by exact_mod_cast (show 0<Z by omega)
  have lower : (4:ℚ)≤Z := by exact_mod_cast z4
  have yy : (0:ℚ)<Y := by exact_mod_cast yp
  have yz : (Z:ℚ)≤Y := by exact_mod_cast big
  have eqQ : ((Z:ℚ)+1)*G=Z*Y+1 := by exact_mod_cast factor
  have z8 : (8:ℚ)≤Z := by exact_mod_cast ((by decide : 8≤(2:ℕ)^6).trans (Nat.pow_le_pow_right (by decide) large))
  have identity : 1-(G:ℚ)/Y=(Y-1)/(((Z:ℚ)+1)*Y) := by
    field_simp [ne_of_gt yy,show (Z:ℚ)+1≠0 by linarith]; nlinarith only [eqQ]
  have strong : 3/(4*(Z:ℚ))<1-(G:ℚ)/Y := by
    rw [identity,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr yz) (show 0≤(Z:ℚ)-3 by linarith),
      mul_nonneg (sub_nonneg.mpr z8) (le_of_lt zp),zp]
  have denom : 0<3*(4*(Z:ℚ)-2) := by linarith
  have weak : (8:ℚ)/(3*(4*(Z:ℚ)-2))<3/(4*(Z:ℚ)) := by
    rw [div_lt_div_iff₀ denom (by positivity)]; linarith
  have zpwr : (2:ℚ)^(T+2)=4*(Z:ℚ) := by dsimp [Z]; push_cast; rw [pow_add]; ring
  rw [zpwr] at tail
  linarith only [gap,tail,strong,weak]

end ZComponents


/-! Identify the dyadic normalization of both source components. -/
namespace ZComponents
open Finset

def level_u4 (h : ℕ) := (3^h).log2

theorem levels_u4 {h : ℕ} (hh:h≤9) :
    2^(level_u4 h)≤3^h ∧ 3^h<2^(level_u4 h+1) ∧ level_u4 h≤14 := by
  interval_cases h <;> decide +kernel

theorem dyadic_split_u4 {A B a : ℕ} (eq : A*B=2^(a-14)*3^9) :
    ∃ u h : ℕ,u≤a-14 ∧ h≤9 ∧ A=2^u*3^h ∧ B=2^(a-14-u)*3^(9-h) := by
  have cd : A∣2^(a-14)*3^9 := eq ▸ dvd_mul_right A B
  obtain ⟨f,g,df,dg,fg⟩ := exists_dvd_and_dvd_of_dvd_mul cd
  obtain ⟨u,hu,fu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp df
  obtain ⟨h,hh,gh⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp dg
  rw [fu,gh] at fg
  refine ⟨u,h,hu,hh,fg,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (n:=2^u*3^h) (by positivity)
  conv_lhs => rw [←fg,eq]
  have x : 2^(a-14)=2^u*2^(a-14-u) := by rw [←pow_add]; congr 1; omega
  have y : 3^9=3^h*3^(9-h) := by rw [←pow_add]; congr 1; omega
  rw [x,y]; ring

theorem source_le_u4 {F C : ℕ} {P : Finset ℕ} (pr : ∀p∈P,0<p)
    (eq : F*(∏q∈P,(q+1))=C*(∏q∈P,q)) : F≤C := by
  have inc : (∏q∈P,q)≤∏q∈P,(q+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left F inc).trans_eq eq) (prod_pos pr)

theorem normalized_u4 {T a G u h : ℕ} (hh:h≤9) (tbig : 100≤T) (ta:T≤a)
    (factor : (2^T+1)*G=2^a+1) (lo : 2^T+1≤2^u*3^h)
    (hi : (2^u*3^h)*G≤2^(a-14)*3^9) : u+level_u4 h=T := by
  obtain ⟨low,high,_⟩:=levels_u4 hh
  have ga : 0<G := by
    by_contra! e
    have z:G=0 := by omega
    simp [z] at factor
  have pa : (16384:ℕ)*2^(a-14)=2^a := by
    calc 16384*2^(a-14) = 2^(14+(a-14)) := by rw [pow_add]; norm_num
         _ = 2^a := by congr 1; omega
  have up : 16384*(2^u*3^h)<19683*(2^T+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=G)
    have high' := Nat.mul_le_mul_left 16384 hi
    calc 16384*(2^u*3^h)*G ≤ 2^a*19683 := by
           calc _ = 16384*((2^u*3^h)*G) := by ring
                _ ≤ 16384*(2^(a-14)*3^9) := high'
                _ = 2^a*19683 := by rw [←pa]; ring
         _ < 19683*(2^T+1)*G := by nlinarith only [factor]
  apply Nat.le_antisymm
  · by_contra! more
    have lead : 2^(T+1)≤2^(u+level_u4 h) := Nat.pow_le_pow_right (by decide) more
    have cmp := Nat.mul_le_mul_left (2^u) low
    rw [pow_add 2 u (level_u4 h)] at lead
    have zz : 1048576≤(2:ℕ)^T := (by decide : 1048576≤2^20).trans (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_succ] at lead
    omega
  · by_contra! less
    have lead : 2^(u+(level_u4 h+1))≤2^T := Nat.pow_le_pow_right (by decide) (by omega)
    have cmp:=Nat.mul_lt_mul_of_pos_left high (by positivity : 0<2^u)
    rw [pow_add] at lead
    omega

theorem source_errors_u4 {T a G : ℕ} (big:100≤T) (le:T≤a)
    (factor : (2^T+1)*G=2^a+1) :
    0<G ∧ (2:ℚ)^T ≤ (1+1/(2:ℚ)^100)*((2:ℚ)^T+1) ∧
    (2:ℚ)^T+1 ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^T ∧
    (2:ℚ)^(a-T) ≤ (1+1/(2:ℚ)^100)*G ∧
    (G:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^(a-T) := by
  let Z : ℕ := 2^T
  let Y : ℕ := 2^(a-T)
  have za : Z*Y=2^a := by dsimp [Y,Z]; rw [←pow_add]; congr 1; omega
  rw [←za] at factor
  change (Z+1)*G=Z*Y+1 at factor
  have g : 0<G := by
    by_contra! bad
    have hg:G=0 := by omega
    simp [hg] at factor
  have yy : 0<Y := by dsimp [Y]; positivity
  have bound : (2:ℕ)^100≤Z := Nat.pow_le_pow_right (by decide) big
  have eq : ((Z:ℚ)+1)*G=Z*Y+1 := by exact_mod_cast factor
  have bnd : (2:ℚ)^100≤Z := by exact_mod_cast bound
  have zy : (0:ℚ)<Z := by dsimp [Z]; positivity
  have gy : G≤Y := by nlinarith only [factor,yy]
  have gyQ : (G:ℚ)≤Y := by exact_mod_cast gy
  have diff : 0≤(Y:ℚ)-G := sub_nonneg.mpr gyQ
  have diffZ:=mul_nonneg (sub_nonneg.mpr bnd) diff
  change 0<G ∧ (2:ℚ)^T≤_ ∧ _ ∧ _ ∧ _
  have zq : (Z:ℚ)=(2:ℚ)^T := by dsimp [Z]; push_cast; rfl
  have yq : (Y:ℚ)=(2:ℚ)^(a-T) := by dsimp [Y]; push_cast; rfl
  rw [←zq,←yq]
  refine ⟨g,?_,?_,?_,?_⟩
  · nlinarith only [zy]
  · linarith only [bnd]
  · nlinarith only [eq,diffZ]
  · linarith only [gyQ,show (0:ℚ)≤Y by positivity]


end ZComponents

/-! Bounds for the two exact dyadic valuations of the even exponent. -/
namespace ZComponents
open Finset

def component_root_u4 {h u d t F : ℕ} {P : Finset ℕ}
    (ht : u+d=t) (pf : 0<F)
    (lo : (2:ℚ)^t ≤ (1+1/(2:ℚ)^100)*F) (hi : (F:ℚ) ≤ (1+2/(2:ℚ)^100)*(2:ℚ)^t)
    (pr : ∀p∈P,p.Prime ∧ 3<p ∧ p∉({5,7,13,17,19,103,617,398581}:Finset ℕ))
    (eq : F*(∏q∈P,(q+1))=2^u*3^h*(∏q∈P,q)) :
    Realizes_u4 ⟨3,h,2^d,∅⟩ := by
  refine ⟨F,t,P,pf,lo,hi,(fun p hp=>⟨(pr p hp).1,(pr p hp).2.1,(pr p hp).2⟩),(by simp),?_⟩
  dsimp only
  rw [←ht,pow_add]
  simp only [prod_empty,mul_one]
  linear_combination 2^d*eq

/-- Trees needed: ⟨3,2,8,∅⟩. -/
theorem exact_bound_u4 (key_2_8 : Impossible_u4 ⟨3,2,8,∅⟩)
    {T n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (ex:n.factorization 3=13)
    (tbig : 100≤T) (composite : ¬(T+1).Prime)
    (res : padicValNat 2 n%(2*T)=T) : padicValNat 2 n ≤ T := by
  classical
  let a:=padicValNat 2 n
  change a%(2*T)=T at res
  change a≤T
  by_contra! greater
  let m:=a/(2*T)
  have hm : a=T*(2*m+1) := by
    have id:=Nat.mod_add_div a (2*T)
    rw [res] at id
    change T+2*T*m=a at id
    linear_combination -id
  have posm : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro m0
    simp only [m0,mul_zero,zero_add,mul_one] at hm
    exact (Nat.ne_of_gt greater) hm
  have long : 3*T≤a := by nlinarith only [hm,Nat.mul_le_mul_left T posm]
  obtain ⟨P,pr,balance⟩:=stripped_u4 perfect rep ex
  change (2^a+1)*32768*(∏p∈P,(p+1))=2^(a+1)*19683*(∏p∈P,p) at balance
  have raw : (2^a+1)*(∏p∈P,(p+1))=2^(a-14)*3^9*(∏p∈P,p) := by
    have pow : (2:ℕ)^(a+1)=32768*2^(a-14) := by
      calc 2^(a+1)=2^(15+(a-14)) := by congr 1; omega
           _=32768*2^(a-14) := by rw [pow_add]; norm_num
    rw [pow] at balance
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<32768)
    linear_combination balance
  have fdiv : 2^T+1∣2^a+1 := by
    have odd : Odd (2*m+1) := ⟨m,rfl⟩
    have d:=odd.nat_add_dvd_pow_add_pow (2^T) 1
    simpa only [one_pow,←pow_mul,←hm] using d
  obtain ⟨G,fac⟩:=fdiv
  have eqFG : (2^T+1)*G*(∏p∈P,(p+1))=2^(a-14)*3^9*(∏p∈P,p) := by rw [←fac]; exact raw
  obtain ⟨L,R,_,un,C,D,cd,left,right⟩:=partition_source_u4 P (2^T+1) G _ (fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩) eqFG
  obtain ⟨u,h,hu,hh,cform,dform⟩:=dyadic_split_u4 cd
  have lp : L⊆P := un ▸ subset_union_left
  have rp : R⊆P := un ▸ subset_union_right
  have fl := source_le_u4 (fun p hp=>(pr p (lp hp)).1.pos) left
  have gr := source_le_u4 (fun p hp=>(pr p (rp hp)).1.pos) right
  rw [cform] at fl left
  rw [dform] at right
  have upper : (2^u*3^h)*G ≤ 2^(a-14)*3^9 := (Nat.mul_le_mul_left _ gr).trans_eq (by simpa [cform] using cd)
  have norm := normalized_u4 hh tbig greater.le fac.symm fl upper
  have lvS := (levels_u4 hh).2.2
  have compnorm : a-14-u + (14-level_u4 h)=a-T := by omega
  obtain ⟨gp,fl,fu,gl,gu⟩ := source_errors_u4 tbig greater.le fac.symm
  have lf := component_root_u4 norm (show 0<2^T+1 by positivity) (by exact_mod_cast fl) (by exact_mod_cast fu)
    (fun p hp=>pr p (lp hp)) left
  have rf := component_root_u4 compnorm gp gl gu (fun p hp=>pr p (rp hp)) right
  have hzero (hz:h=0) : False := by
    subst h
    have ll : level_u4 0=0 := by decide
    rw [ll,Nat.add_zero] at norm
    simp [norm] at left
    have impossible := source_le_u4 (fun p hp=>(pr p (lp hp)).1.pos) left
    omega
  have hfiv (hh5:h=9) : False := by
    subst h
    have l0 : 14-level_u4 9=0 := by decide +kernel
    rw [l0,Nat.add_zero] at compnorm
    simp only [Nat.sub_self,pow_zero,mul_one,compnorm] at right
    have twoT : T≤a-T := by omega
    have ff : (2^T+1)*G=2^T*2^(a-T)+1 := by rw [←pow_add,show T+(a-T)=a by omega]; exact fac.symm
    exact no_zero_complement_u4 (by omega) composite (Nat.pow_le_pow_right (by decide) twoT) ff
        (fun p hp=>⟨(pr p (rp hp)).1,(pr p (rp hp)).2.1⟩) ⟨_,rfl⟩ right
  interval_cases h
  · exact hzero rfl
  · exact abundant_u4 _ (by decide +kernel) rf
  · exact key_2_8 lf
  · exact abundant_u4 _ (by decide +kernel) rf
  · exact abundant_u4 _ (by decide +kernel) rf
  · exact abundant_u4 _ (by decide +kernel) rf
  · exact abundant_u4 _ (by decide +kernel) rf
  · exact key_2_8 rf
  · exact abundant_u4 _ (by decide +kernel) rf
  · exact hfiv rfl

end ZComponents

/-! Explicit finite component certificates. Each closed finite test is checked by the kernel. -/
namespace ZComponents
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_0_u4 : Impossible_u4 ⟨61,1,8192,{47,61}⟩ := by
  apply certify_u4 (h:=⟨63,504,7,2/190,fun f=>if f=47 then 2/503 else if f=61 then 2/486 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_1_u4 : Impossible_u4 ⟨47,1,4096,{31,47}⟩ := by
  apply certify_u4 (h:=⟨63,252,7,2/190,fun f=>if f=31 then 2/251 else if f=47 then 2/251 else 0⟩) (kids:=[⟨61,1,8192,{47,61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_0_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_2_u4 : Impossible_u4 ⟨61,2,512,{61}⟩ := by
  apply certify_u4 (h:=⟨63,252,7,2/140,fun f=>if f=61 then 2/251 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_3_u4 : Impossible_u4 ⟨31,2,256,{31}⟩ := by
  apply certify_u4 (h:=⟨63,126,7,2/125,fun f=>if f=31 then 2/125 else 0⟩) (kids:=[⟨47,1,4096,{31,47}⟩,⟨61,2,512,{61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_1_u4
  · exact node_2_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_4_u4 : Impossible_u4 ⟨31,1,1024,{11,31}⟩ := abundant_u4 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_5_u4 : Impossible_u4 ⟨127,1,4096,{11,127}⟩ := by
  apply certify_u4 (h:=⟨130,520,13,2/173,fun f=>if f=11 then 2/519 else if f=127 then 2/519 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_6_u4 : Impossible_u4 ⟨23,0,256,{11,23}⟩ := abundant_u4 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_7_u4 : Impossible_u4 ⟨6007,0,8388608,{11,127,6007}⟩ := by
  apply certify_u4 (h:=⟨6069,388416,13,2/388415,fun f=>if f=11 then 2/388415 else if f=127 then 2/388415 else if f=6007 then 2/388415 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_8_u4 : Impossible_u4 ⟨751,0,1048576,{11,127,751}⟩ := by
  apply certify_u4 (h:=⟨6029,48232,13,2/48231,fun f=>if f=11 then 2/48231 else if f=127 then 2/48231 else if f=751 then 2/48231 else 0⟩) (kids:=[⟨6007,0,8388608,{11,127,6007}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_7_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_9_u4 : Impossible_u4 ⟨1033,0,131072,{127,1033}⟩ := by
  apply certify_u4 (h:=⟨1119,8952,13,2/8951,fun f=>if f=127 then 2/8951 else if f=1033 then 2/8262 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_10_u4 : Impossible_u4 ⟨127,0,65536,{11,47,127}⟩ := by
  apply certify_u4 (h:=⟨1038,4152,13,2/4151,fun f=>if f=11 then 2/4151 else if f=47 then 2/4151 else if f=127 then 2/4151 else 0⟩) (kids:=[⟨751,0,1048576,{11,127,751}⟩,⟨1033,0,131072,{127,1033}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_8_u4
  · exact node_9_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_11_u4 : Impossible_u4 ⟨47,0,512,{11,47}⟩ := by
  apply certify_u4 (h:=⟨128,512,13,2/511,fun f=>if f=11 then 2/511 else if f=47 then 2/511 else 0⟩) (kids:=[⟨127,0,65536,{11,47,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_10_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_12_u4 : Impossible_u4 ⟨127,1,16384,{43,127}⟩ := abundant_u4 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_13_u4 : Impossible_u4 ⟨47,0,2048,{43,47}⟩ := abundant_u4 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_14_u4 : Impossible_u4 ⟨191,0,8192,{43,191}⟩ := by
  apply certify_u4 (h:=⟨397,3176,13,2/3175,fun f=>if f=43 then 2/3175 else if f=191 then 2/3175 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_15_u4 : Impossible_u4 ⟨257,0,256,{257}⟩ := by
  apply certify_u4 (h:=⟨259,1036,13,2/1035,fun f=>if f=257 then 2/1035 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_16_u4 : Impossible_u4 ⟨43,1,128,{43}⟩ := by
  apply certify_u4 (h:=⟨258,1032,13,2/382,fun f=>if f=43 then 2/1031 else 0⟩) (kids:=[⟨127,1,16384,{43,127}⟩,⟨47,0,2048,{43,47}⟩,⟨191,0,8192,{43,191}⟩,⟨257,0,256,{257}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact node_12_u4
  · exact node_13_u4
  · exact node_14_u4
  · exact node_15_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_17_u4 : Impossible_u4 ⟨11,1,32,{11}⟩ := by
  apply certify_u4 (h:=⟨128,256,13,2/190,fun f=>if f=11 then 2/255 else 0⟩) (kids:=[⟨31,1,1024,{11,31}⟩,⟨127,1,4096,{11,127}⟩,⟨23,0,256,{11,23}⟩,⟨47,0,512,{11,47}⟩,⟨43,1,128,{43}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  · exact node_4_u4
  · exact node_5_u4
  · exact node_6_u4
  · exact node_11_u4
  · exact node_16_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_18_u4 : Impossible_u4 ⟨127,0,4194304,{23,31,47,127}⟩ := by
  apply certify_u4 (h:=⟨140,1120,13,2/1119,fun f=>if f=23 then 2/366 else if f=31 then 2/990 else if f=47 then 2/750 else if f=127 then 2/1119 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_19_u4 : Impossible_u4 ⟨127,0,8388608,{23,47,61,127}⟩ := abundant_u4 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_20_u4 : Impossible_u4 ⟨751,0,16777216,{61,367,751}⟩ := by
  apply certify_u4 (h:=⟨763,6104,13,2/6103,fun f=>if f=61 then 2/1950 else if f=367 then 2/6103 else if f=751 then 2/6006 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_21_u4 : Impossible_u4 ⟨8191,0,1099511627776,{367,487,751,8191}⟩ := abundant_u4 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_22_u4 : Impossible_u4 ⟨11743,0,4294967296,{487,751,11743}⟩ := abundant_u4 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_23_u4 : Impossible_u4 ⟨15583,0,4294967296,{367,751,15583}⟩ := abundant_u4 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_24_u4 : Impossible_u4 ⟨6007,0,1073741824,{367,487,6007}⟩ := abundant_u4 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_25_u4 : Impossible_u4 ⟨751,0,134217728,{367,487,751}⟩ := by
  apply certify_u4 (h:=⟨26380,211040,17,2/211039,fun f=>if f=367 then 2/211039 else if f=487 then 2/211039 else if f=751 then 2/211039 else 0⟩) (kids:=[⟨8191,0,1099511627776,{367,487,751,8191}⟩,⟨11743,0,4294967296,{487,751,11743}⟩,⟨15583,0,4294967296,{367,751,15583}⟩,⟨6007,0,1073741824,{367,487,6007}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact node_21_u4
  · exact node_22_u4
  · exact node_23_u4
  · exact node_24_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_26_u4 : Impossible_u4 ⟨8191,0,137438953472,{47,487,733,8191}⟩ := abundant_u4 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_27_u4 : Impossible_u4 ⟨137803,0,8796093022208,{487,131071,137803}⟩ := by
  apply certify_u4 (h:=⟨149253,1194024,19,2/1194023,fun f=>if f=487 then 2/1194023 else if f=131071 then 2/1194023 else if f=137803 then 2/1194023 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_28_u4 : Impossible_u4 ⟨131071,0,2199023255552,{47,487,733,131071}⟩ := by
  apply certify_u4 (h:=⟨138727,1109816,19,2/1109815,fun f=>if f=47 then 2/770046 else if f=487 then 2/1109815 else if f=733 then 2/1109815 else if f=131071 then 2/1109815 else 0⟩) (kids:=[⟨137803,0,8796093022208,{487,131071,137803}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_27_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_29_u4 : Impossible_u4 ⟨751,0,268435456,{487,733,751}⟩ := abundant_u4 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_30_u4 : Impossible_u4 ⟨15583,0,536870912,{47,733,15583}⟩ := abundant_u4 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_31_u4 : Impossible_u4 ⟨733,0,16777216,{47,487,733}⟩ := by
  apply certify_u4 (h:=⟨132631,530524,19,2/530523,fun f=>if f=47 then 2/275604 else if f=487 then 2/530523 else if f=733 then 2/275604 else 0⟩) (kids:=[⟨8191,0,137438953472,{47,487,733,8191}⟩,⟨131071,0,2199023255552,{47,487,733,131071}⟩,⟨751,0,268435456,{487,733,751}⟩,⟨15583,0,536870912,{47,733,15583}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · exact node_26_u4
  · exact node_28_u4
  · exact node_29_u4
  · exact node_30_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_32_u4 : Impossible_u4 ⟨487,0,8388608,{47,367,487}⟩ := by
  apply certify_u4 (h:=⟨1097,8776,13,2/8775,fun f=>if f=47 then 2/8775 else if f=367 then 2/8775 else if f=487 then 2/8775 else 0⟩) (kids:=[⟨751,0,134217728,{367,487,751}⟩,⟨733,0,16777216,{47,487,733}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_25_u4
  · exact node_31_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_33_u4 : Impossible_u4 ⟨16381,0,140737488355328,{733,751,15607,16381}⟩ := abundant_u4 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_34_u4 : Impossible_u4 ⟨15607,0,70368744177664,{733,751,8191,15607}⟩ := by
  apply certify_u4 (h:=⟨43101,344808,17,2/344807,fun f=>if f=733 then 2/344807 else if f=751 then 2/344807 else if f=8191 then 2/262110 else if f=15607 then 2/344807 else 0⟩) (kids:=[⟨16381,0,140737488355328,{733,751,15607,16381}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_33_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_35_u4 : Impossible_u4 ⟨16381,0,17592186044416,{733,751,1951,16381}⟩ := by
  apply certify_u4 (h:=⟨40500,324000,17,2/323999,fun f=>if f=733 then 2/323999 else if f=751 then 2/323999 else if f=1951 then 2/249726 else if f=16381 then 2/323999 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_36_u4 : Impossible_u4 ⟨8191,0,8796093022208,{733,751,1951,8191}⟩ := by
  apply certify_u4 (h:=⟨18267,146136,17,2/146135,fun f=>if f=733 then 2/146135 else if f=751 then 2/146135 else if f=1951 then 2/146135 else if f=8191 then 2/146135 else 0⟩) (kids:=[⟨15607,0,70368744177664,{733,751,8191,15607}⟩,⟨16381,0,17592186044416,{733,751,1951,16381}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_34_u4
  · exact node_35_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_37_u4 : Impossible_u4 ⟨8191,0,70368744177664,{733,1951,6007,8191}⟩ := abundant_u4 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_38_u4 : Impossible_u4 ⟨131071,0,9007199254740992,{733,6007,15607,131071}⟩ := abundant_u4 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_39_u4 : Impossible_u4 ⟨1048573,0,72057594037927936,{733,6007,15607,1048573}⟩ := abundant_u4 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_40_u4 : Impossible_u4 ⟨524287,0,36028797018963968,{733,6007,15607,524287}⟩ := by
  apply certify_u4 (h:=⟨2418814,9675256,31,2/9675255,fun f=>if f=733 then 2/9675255 else if f=6007 then 2/9675255 else if f=15607 then 2/9675255 else if f=524287 then 2/9675255 else 0⟩) (kids:=[⟨1048573,0,72057594037927936,{733,6007,15607,1048573}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_39_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_41_u4 : Impossible_u4 ⟨524287,0,1152921504606846976,{733,6007,499423,524287}⟩ := abundant_u4 _ (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_42_u4 : Impossible_u4 ⟨499423,0,2199023255552,{733,6007,499423}⟩ := by
  apply certify_u4 (h:=⟨2045396,8181584,31,2/8181583,fun f=>if f=733 then 2/8181583 else if f=6007 then 2/8181583 else if f=499423 then 2/8181583 else 0⟩) (kids:=[⟨524287,0,1152921504606846976,{733,6007,499423,524287}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_41_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_43_u4 : Impossible_u4 ⟨15607,0,68719476736,{733,6007,15607}⟩ := by
  apply certify_u4 (h:=⟨554557,2218228,31,2/2218227,fun f=>if f=733 then 2/2218227 else if f=6007 then 2/2218227 else if f=15607 then 2/2218227 else 0⟩) (kids:=[⟨131071,0,9007199254740992,{733,6007,15607,131071}⟩,⟨524287,0,36028797018963968,{733,6007,15607,524287}⟩,⟨499423,0,2199023255552,{733,6007,499423}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_38_u4
  · exact node_40_u4
  · exact node_42_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_44_u4 : Impossible_u4 ⟨6007,0,8589934592,{733,1951,6007}⟩ := by
  apply certify_u4 (h:=⟨22799,182392,17,2/182391,fun f=>if f=733 then 2/182391 else if f=1951 then 2/182391 else if f=6007 then 2/182391 else 0⟩) (kids:=[⟨8191,0,70368744177664,{733,1951,6007,8191}⟩,⟨15607,0,68719476736,{733,6007,15607}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_37_u4
  · exact node_43_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_45_u4 : Impossible_u4 ⟨1951,0,1073741824,{733,751,1951}⟩ := by
  apply certify_u4 (h:=⟨8238,65904,17,2/65903,fun f=>if f=733 then 2/65903 else if f=751 then 2/65903 else if f=1951 then 2/15606 else 0⟩) (kids:=[⟨8191,0,8796093022208,{733,751,1951,8191}⟩,⟨6007,0,8589934592,{733,1951,6007}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_36_u4
  · exact node_44_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_46_u4 : Impossible_u4 ⟨751,0,33554432,{61,733,751}⟩ := by
  apply certify_u4 (h:=⟨2043,130752,13,2/130751,fun f=>if f=61 then 2/31230 else if f=733 then 2/130751 else if f=751 then 2/6006 else 0⟩) (kids:=[⟨1951,0,1073741824,{733,751,1951}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_45_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_47_u4 : Impossible_u4 ⟨733,0,2097152,{47,61,733}⟩ := by
  apply certify_u4 (h:=⟨757,6056,13,2/6055,fun f=>if f=47 then 2/6055 else if f=61 then 2/1950 else if f=733 then 2/6055 else 0⟩) (kids:=[⟨751,0,33554432,{61,733,751}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_46_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_48_u4 : Impossible_u4 ⟨367,0,1048576,{47,61,367}⟩ := by
  apply certify_u4 (h:=⟨758,3032,13,2/3031,fun f=>if f=47 then 2/3031 else if f=61 then 2/1950 else if f=367 then 2/3031 else 0⟩) (kids:=[⟨751,0,16777216,{61,367,751}⟩,⟨487,0,8388608,{47,367,487}⟩,⟨733,0,2097152,{47,61,733}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_20_u4
  · exact node_32_u4
  · exact node_47_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_49_u4 : Impossible_u4 ⟨751,0,8388608,{23,487,751}⟩ := by
  apply certify_u4 (h:=⟨763,6104,13,2/6103,fun f=>if f=23 then 2/1470 else if f=487 then 2/6103 else if f=751 then 2/6006 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_50_u4 : Impossible_u4 ⟨487,0,524288,{23,47,487}⟩ := by
  apply certify_u4 (h:=⟨753,3012,13,2/3011,fun f=>if f=23 then 2/1470 else if f=47 then 2/3011 else if f=487 then 2/3011 else 0⟩) (kids:=[⟨751,0,8388608,{23,487,751}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_49_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_51_u4 : Impossible_u4 ⟨61,0,65536,{23,47,61}⟩ := by
  apply certify_u4 (h:=⟨488,1952,13,2/1951,fun f=>if f=23 then 2/1470 else if f=47 then 2/750 else if f=61 then 2/1950 else 0⟩) (kids:=[⟨127,0,8388608,{23,47,61,127}⟩,⟨367,0,1048576,{47,61,367}⟩,⟨487,0,524288,{23,47,487}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_19_u4
  · exact node_48_u4
  · exact node_50_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_52_u4 : Impossible_u4 ⟨47,0,32768,{23,31,47}⟩ := by
  apply certify_u4 (h:=⟨129,516,13,2/515,fun f=>if f=23 then 2/366 else if f=31 then 2/515 else if f=47 then 2/515 else 0⟩) (kids:=[⟨127,0,4194304,{23,31,47,127}⟩,⟨61,0,65536,{23,47,61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_18_u4
  · exact node_51_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_53_u4 : Impossible_u4 ⟨191,0,33554432,{23,61,127,191}⟩ := by
  apply certify_u4 (h:=⟨195,1560,13,2/1559,fun f=>if f=23 then 2/366 else if f=61 then 2/486 else if f=127 then 2/1559 else if f=191 then 2/1559 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_54_u4 : Impossible_u4 ⟨137,0,1048576,{61,127,137}⟩ := by
  apply certify_u4 (h:=⟨140,560,13,2/559,fun f=>if f=61 then 2/486 else if f=127 then 2/559 else if f=137 then 2/546 else 0⟩) (kids:=[]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simp
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_55_u4 : Impossible_u4 ⟨127,1,524288,{23,61,127}⟩ := by
  apply certify_u4 (h:=⟨193,772,13,2/382,fun f=>if f=23 then 2/366 else if f=61 then 2/486 else if f=127 then 2/771 else 0⟩) (kids:=[⟨191,0,33554432,{23,61,127,191}⟩,⟨137,0,1048576,{61,127,137}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_53_u4
  · exact node_54_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_56_u4 : Impossible_u4 ⟨61,1,4096,{23,61}⟩ := by
  apply certify_u4 (h:=⟨128,256,13,2/190,fun f=>if f=23 then 2/255 else if f=61 then 2/255 else 0⟩) (kids:=[⟨127,1,524288,{23,61,127}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_55_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_57_u4 : Impossible_u4 ⟨31,1,2048,{23,31}⟩ := by
  apply certify_u4 (h:=⟨63,504,7,2/190,fun f=>if f=23 then 2/366 else if f=31 then 2/503 else 0⟩) (kids:=[⟨47,0,32768,{23,31,47}⟩,⟨61,1,4096,{23,61}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · exact node_52_u4
  · exact node_56_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_58_u4 : Impossible_u4 ⟨23,1,64,{23}⟩ := by
  apply certify_u4 (h:=⟨32,512,7,2/46,fun f=>if f=23 then 2/366 else 0⟩) (kids:=[⟨31,1,2048,{23,31}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact node_57_u4
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem node_59_u4 : Impossible_u4 ⟨3,2,8,∅⟩ := by
  apply certify_u4 (h:=⟨32,64,7,2/46,fun f=>0⟩) (kids:=[⟨31,2,256,{31}⟩,⟨11,1,32,{11}⟩,⟨23,1,64,{23}⟩]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  · exact node_3_u4
  · exact node_17_u4
  · exact node_58_u4
theorem key_2_8_proof_u4 : Impossible_u4 ⟨3,2,8,∅⟩ := node_59_u4
end ZComponents
private theorem h_3 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  refine ⟨700, ?_⟩
  intro n perfect rep ex hodd _ hd357 _ _ _ _ _ _
  let a := padicValNat 2 n
  change a % 2 = 1 at hodd
  change 3 ∣ a ∨ 5 ∣ a ∨ 7 ∣ a at hd357
  change a ≤ 700
  by_contra! hgt
  have hd_ex : ∃ q : ℕ, 3 ≤ q ∧ q ≤ 7 ∧ q % 2 = 1 ∧ q ∣ a := by
    rcases hd357 with h3 | h5 | h7
    · exact ⟨3, by omega, by omega, by omega, h3⟩
    · exact ⟨5, by omega, by omega, by omega, h5⟩
    · exact ⟨7, by omega, by omega, by omega, h7⟩
  obtain ⟨q, hqlo, hqhi, hqmod, hqd⟩ := hd_ex
  let T := a / q
  have hTq : T * q = a := Nat.div_mul_cancel hqd
  have hT100 : 100 ≤ T := by
    by_contra! hlt
    have := Nat.mul_le_mul (by omega : T ≤ 99) hqhi
    omega
  have hTmod : T % 2 = 1 := by
    by_contra hne
    have hT0 : T % 2 = 0 := by omega
    have h0 : a % 2 = 0 := by
      rw [← hTq, Nat.mul_mod, hT0]
      simp
    omega
  have hcomp : ¬ (T + 1).Prime := by
    intro hp
    have hd : 2 ∣ T + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have heq : 2 = T + 1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
    omega
  have hres : a % (2 * T) = T := by
    obtain ⟨k, hk⟩ : ∃ k, q = 2 * k + 1 := ⟨q / 2, by omega⟩
    have ha_eq : a = T + 2 * T * k := by
      calc a = T * q := hTq.symm
           _ = T * (2 * k + 1) := by rw [hk]
           _ = T + 2 * T * k := by ring
    rw [ha_eq, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  have hbound := ZComponents.exact_bound_u4 ZComponents.key_2_8_proof_u4
    perfect rep ex hT100 hcomp hres
  change a ≤ T at hbound
  have hbig : 2 * T ≤ a := by
    have := Nat.mul_le_mul_left T (by omega : 2 ≤ q)
    omega
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.main h_1 h_3
