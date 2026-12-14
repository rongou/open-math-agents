import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Push
import Mathlib.Data.Finset.Range

/-!
# Small-prime exclusions in the sole repeated odd prime 3 branch

This single-file proof assembles the plan announced by in desk
note246107, independently reconstructed exact successor paths, and recursive
Lucas certificates. Generic balance forcing and collision arguments retain
their attribution to PR45805; the accepted balance_764
theorem is used through its public qualified name. FactorDB was used only
for factor hints, which the proof verifies through explicit certificates.
-/

/- Component: QuotientResidue.lean -/
/-!
Elementary interfaces for replaying's certificate plan, desk note
246107. These are arithmetic helpers, not a proof of the unitary-perfect target.
-/

namespace OMA.Core3QuotientResidue
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem quotient_odd {a : ℕ} (ha : a % 16 = 8) : Odd (a / 8) := by
  refine ⟨a / 16, ?_⟩
  omega
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem quotient_prime_residue {a q : ℕ} (ha : a % 16 = 8)
    (hq : q.Prime) (hd : q ∣ a / 8) : a % (16 * q) = 8 * q := by
  obtain ⟨k, hk⟩ := hd
  have hkOdd : Odd k := (Nat.odd_mul.mp (hk ▸ quotient_odd ha)).2
  obtain ⟨t, ht⟩ := hkOdd
  have ha8 : a = 8 * (a / 8) := by omega
  have he : a = 16 * q * t + 8 * q := by
    rw [ha8, hk, ht]
    ring
  have hz : (16 * q * t) % (16 * q) = 0 := Nat.mod_eq_zero_of_dvd ⟨t, rfl⟩
  rw [he, Nat.add_mod, hz, zero_add, Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by have := hq.pos; omega)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem two_not_dvd_quotient {a : ℕ} (ha : a % 16 = 8) : ¬ 2 ∣ a / 8 := by
  have h := Nat.odd_iff.mp (quotient_odd ha)
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- The elementary 12-prime exclusion from's desk note 246107.
The remaining 19 certificate cases are not asserted here. -/
theorem not_mem_excluded_primes {a q : ℕ} (ha : a % 16 = 8)
    (hq : q.Prime) (hd : q ∣ a / 8)
    (hfirst : ∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32,
      33, 34, 35, 37, 38, 39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64,
      65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91, 94, 95, 97, 106,
      112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
      143, 146, 147, 149, 152, 155, 157} : Finset ℕ), a % (2 * d) ≠ d)
    (hsecond : ∀ D ∈ ({232, 248, 296, 344, 440, 536, 712, 776, 824, 968} :
      Finset ℕ), a % (2 * D) ≠ D) :
    q ∉ ({2, 3, 7, 19, 29, 31, 37, 43, 67, 89, 97, 103} : Finset ℕ) := by
  intro hm
  have hres := quotient_prime_residue ha hq hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact two_not_dvd_quotient ha hd
  · exact hfirst 24 (by simp) (by simpa using hres)
  · exact hfirst 56 (by simp) (by simpa using hres)
  · exact hfirst 152 (by simp) (by simpa using hres)
  · exact hsecond 232 (by decide) (by simpa using hres)
  · exact hsecond 248 (by decide) (by simpa using hres)
  · exact hsecond 296 (by decide) (by simpa using hres)
  · exact hsecond 344 (by decide) (by simpa using hres)
  · exact hsecond 536 (by decide) (by simpa using hres)
  · exact hsecond 712 (by decide) (by simpa using hres)
  · exact hsecond 776 (by decide) (by simpa using hres)
  · exact hsecond 824 (by decide) (by simpa using hres)

end OMA.Core3QuotientResidue

/- Component: SmallCollisionPrimes.lean -/
/-!
# Exact prime certificates for the small exponent-764 collision paths

This file supplies finite Lucas certificates, with no full target-proof claim.
The ten original paths are credited to, desk note 246107.
Their small-prime Lucas data were reconstructed independently in this session.
The q=13 path and full Lucas data were independently reconstructed by the
arithmetic scout; the shared note only asserted that this case had a big certificate.
Inputs: small-prime-lucas-data.json and q13/q13_lucas_certificates.json.
All JSON integers were read with Python arbitrary-precision arithmetic.
-/

namespace OMA.Core3E764.SmallCollisionPrimes
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) :
    (c : ZMod p) ≠ 1 := by
  intro he
  exact h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using he))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem pow_ne_one {p b e c : ℕ} (hc : c % p ≠ 1 % p)
    (he : (b : ZMod p)^e = (c : ZMod p)) : (b : ZMod p)^e ≠ 1 := by
  rw [he]
  exact zmod_ne_one hc
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem lucas_from_factors (n b : ℕ) (fs : List (ℕ × ℕ))
    (hfac : n - 1 = (fs.map (fun pe => pe.1 ^ pe.2)).prod)
    (hp : ∀ pe ∈ fs, Nat.Prime pe.1)
    (hfull : (b : ZMod n)^(n-1) = 1)
    (htests : ∀ pe ∈ fs, (b : ZMod n)^((n-1)/pe.1) ≠ 1) : n.Prime := by
  refine lucas_primality n (b : ZMod n) hfull ?_
  intro q hq hd
  rw [hfac] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp hx
  have heq : q = pe.1 :=
    (Nat.prime_dvd_prime_iff_eq hq (hp pe hpe)).mp (hq.dvd_of_dvd_pow hqx)
  subst q
  exact htests pe hpe
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in


theorem prime_115903 : Nat.Prime 115903 := by norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_203617 : Nat.Prime 203617 := by norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_522827 : Nat.Prime 522827 := by norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_744721 : Nat.Prime 744721 := by norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_1489441 : Nat.Prime 1489441 := by norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_3299941 : Nat.Prime 3299941 := by norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_3308801 : Nat.Prime 3308801 := by norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_4032409 : Nat.Prime 4032409 := by norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_10589741 : Nat.Prime 10589741 := by
  refine lucas_from_factors 10589741 2 [(2, 2), (5, 1), (7, 1), (75641, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (2 : ZMod 10589741)^10589740 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 10589741) (b := 2) (e := 5294870)
        (c := 10589740) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 10589741) (b := 2) (e := 2117948)
        (c := 3033338) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 10589741) (b := 2) (e := 1512820)
        (c := 6110396) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 10589741) (b := 2) (e := 140)
        (c := 5207024) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_22253377 : Nat.Prime 22253377 := by
  refine lucas_from_factors 22253377 5 [(2, 6), (3, 1), (115903, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_115903
  · change (5 : ZMod 22253377)^22253376 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · exact pow_ne_one (p := 22253377) (b := 5) (e := 11126688)
        (c := 22253376) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 22253377) (b := 5) (e := 7417792)
        (c := 65535) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 22253377) (b := 5) (e := 192)
        (c := 5657811) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_119782433 : Nat.Prime 119782433 := by
  refine lucas_from_factors 119782433 3 [(2, 5), (7, 1), (11, 1), (173, 1), (281, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (3 : ZMod 119782433)^119782432 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 119782433) (b := 3) (e := 59891216)
        (c := 119782432) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 119782433) (b := 3) (e := 17111776)
        (c := 56875368) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 119782433) (b := 3) (e := 10889312)
        (c := 65536) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 119782433) (b := 3) (e := 692384)
        (c := 80376334) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 119782433) (b := 3) (e := 426272)
        (c := 62191364) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_2139127681 : Nat.Prime 2139127681 := by
  refine lucas_from_factors 2139127681 14 [(2, 7), (3, 1), (5, 1), (17, 1), (65537, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (14 : ZMod 2139127681)^2139127680 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 2139127681) (b := 14) (e := 1069563840)
        (c := 2139127680) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 2139127681) (b := 14) (e := 713042560)
        (c := 1280083319) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 2139127681) (b := 14) (e := 427825536)
        (c := 1177214020) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 2139127681) (b := 14) (e := 125831040)
        (c := 1566319278) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 2139127681) (b := 14) (e := 32640)
        (c := 574960972) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_4278255361 : Nat.Prime 4278255361 := by
  refine lucas_from_factors 4278255361 23 [(2, 8), (3, 1), (5, 1), (17, 1), (65537, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (23 : ZMod 4278255361)^4278255360 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 4278255361) (b := 23) (e := 2139127680)
        (c := 4278255360) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 4278255361) (b := 23) (e := 1426085120)
        (c := 265752886) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 4278255361) (b := 23) (e := 855651072)
        (c := 65536) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 4278255361) (b := 23) (e := 251662080)
        (c := 2887654611) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 4278255361) (b := 23) (e := 65280)
        (c := 1936053211) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_14254355329 : Nat.Prime 14254355329 := by
  refine lucas_from_factors 14254355329 13 [(2, 7), (3, 1), (71, 1), (522827, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_522827
  · change (13 : ZMod 14254355329)^14254355328 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 14254355329) (b := 13) (e := 7127177664)
        (c := 14254355328) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 14254355329) (b := 13) (e := 4751451776)
        (c := 6219795169) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 14254355329) (b := 13) (e := 200765568)
        (c := 12313507476) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 14254355329) (b := 13) (e := 27264)
        (c := 835828774) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_43717618369 : Nat.Prime 43717618369 := by
  refine lucas_from_factors 43717618369 7 [(2, 6), (3, 2), (23, 1), (3299941, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_3299941
  · change (7 : ZMod 43717618369)^43717618368 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 43717618369) (b := 7) (e := 21858809184)
        (c := 43717618368) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 43717618369) (b := 7) (e := 14572539456)
        (c := 4841435582) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 43717618369) (b := 7) (e := 1900766016)
        (c := 21902536539) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 43717618369) (b := 7) (e := 13248)
        (c := 21440435857) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_131101681409 : Nat.Prime 131101681409 := by
  refine lucas_from_factors 131101681409 3 [(2, 8), (127, 1), (4032409, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_4032409
  · change (3 : ZMod 131101681409)^131101681408 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · exact pow_ne_one (p := 131101681409) (b := 3) (e := 65550840704)
        (c := 131101681408) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 131101681409) (b := 3) (e := 1032296704)
        (c := 26867175662) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 131101681409) (b := 3) (e := 32512)
        (c := 17739623400) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_286297736737 : Nat.Prime 286297736737 := by
  refine lucas_from_factors 286297736737 7 [(2, 5), (3, 1), (11, 1), (79, 2), (43441, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (7 : ZMod 286297736737)^286297736736 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 286297736737) (b := 7) (e := 143148868368)
        (c := 286297736736) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 286297736737) (b := 7) (e := 95432578912)
        (c := 178026525535) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 286297736737) (b := 7) (e := 26027066976)
        (c := 122434056610) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 286297736737) (b := 7) (e := 3624021984)
        (c := 217095428881) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 286297736737) (b := 7) (e := 6590496)
        (c := 180568610765) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_2368179743873 : Nat.Prime 2368179743873 := by
  refine lucas_from_factors 2368179743873 3 [(2, 7), (17, 1), (61, 1), (2437, 1), (7321, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (3 : ZMod 2368179743873)^2368179743872 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 2368179743873) (b := 3) (e := 1184089871936)
        (c := 2368179743872) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 2368179743873) (b := 3) (e := 139304690816)
        (c := 1193340574061) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 2368179743873) (b := 3) (e := 38822618752)
        (c := 785714625728) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 2368179743873) (b := 3) (e := 971760256)
        (c := 2248662558652) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 2368179743873) (b := 3) (e := 323477632)
        (c := 694132211396) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_9864985215783886392970452961 : Nat.Prime 9864985215783886392970452961 := by
  refine lucas_from_factors 9864985215783886392970452961 22 [(2, 5), (3, 2), (5, 1), (7, 1), (13, 1), (17, 1), (97, 1), (193, 1), (241, 1), (673, 1), (65537, 1), (22253377, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_22253377
  · change (22 : ZMod 9864985215783886392970452961)^9864985215783886392970452960 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 9864985215783886392970452961) (b := 22) (e := 4932492607891943196485226480)
        (c := 9864985215783886392970452960) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 9864985215783886392970452961) (b := 22) (e := 3288328405261295464323484320)
        (c := 1370950800923509901867947876) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 9864985215783886392970452961) (b := 22) (e := 1972997043156777278594090592)
        (c := 2306205942038158337588354256) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 9864985215783886392970452961) (b := 22) (e := 1409283602254840913281493280)
        (c := 6694988963205026561048928318) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 9864985215783886392970452961) (b := 22) (e := 758845016598760491766957920)
        (c := 189032893469805174127725152) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 9864985215783886392970452961) (b := 22) (e := 580293247987287434880614880)
        (c := 534236587989126161303339127) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 9864985215783886392970452961) (b := 22) (e := 101700878513235942195571680)
        (c := 9465594342738468873431350388) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 9864985215783886392970452961) (b := 22) (e := 51113913035149670429898720)
        (c := 9596057805721895791066337269) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 9864985215783886392970452961) (b := 22) (e := 40933548613211146858798560)
        (c := 8621503188500762433696094400) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 9864985215783886392970452961) (b := 22) (e := 14658224689129103109911520)
        (c := 2426402769772901353903747413) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 9864985215783886392970452961) (b := 22) (e := 150525431676516874330080)
        (c := 9630190872468189644976636103) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 9864985215783886392970452961) (b := 22) (e := 443302839644692416480)
        (c := 6963457736354780959136908660) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_19729970431567772785940905921 : Nat.Prime 19729970431567772785940905921 := by
  refine lucas_from_factors 19729970431567772785940905921 22 [(2, 6), (3, 2), (5, 1), (7, 1), (13, 1), (17, 1), (97, 1), (193, 1), (241, 1), (673, 1), (65537, 1), (22253377, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_22253377
  · change (22 : ZMod 19729970431567772785940905921)^19729970431567772785940905920 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 19729970431567772785940905921) (b := 22) (e := 9864985215783886392970452960)
        (c := 19729970431567772785940905920) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 19729970431567772785940905921) (b := 22) (e := 6576656810522590928646968640)
        (c := 9622386831297383732792173527) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 19729970431567772785940905921) (b := 22) (e := 3945994086313554557188181184)
        (c := 6913475373460510520722007056) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 19729970431567772785940905921) (b := 22) (e := 2818567204509681826562986560)
        (c := 14292593964574779767895659196) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 19729970431567772785940905921) (b := 22) (e := 1517690033197520983533915840)
        (c := 9431147359863237225918603695) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 19729970431567772785940905921) (b := 22) (e := 1160586495974574869761229760)
        (c := 15914327967838321037169770649) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 19729970431567772785940905921) (b := 22) (e := 203401757026471884391143360)
        (c := 15619466099747315215999803101) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 19729970431567772785940905921) (b := 22) (e := 102227826070299340859797440)
        (c := 17324429200036549644466141513) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 19729970431567772785940905921) (b := 22) (e := 81867097226422293717597120)
        (c := 2285300649970218387238211418) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 19729970431567772785940905921) (b := 22) (e := 29316449378258206219823040)
        (c := 15657842976115509111525984398) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 19729970431567772785940905921) (b := 22) (e := 301050863353033748660160)
        (c := 18678769332342394453315266862) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 19729970431567772785940905921) (b := 22) (e := 886605679289384832960)
        (c := 5159055463131104032371628220) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_39459940863135545571881811841 : Nat.Prime 39459940863135545571881811841 := by
  refine lucas_from_factors 39459940863135545571881811841 23 [(2, 7), (3, 2), (5, 1), (7, 1), (13, 1), (17, 1), (97, 1), (193, 1), (241, 1), (673, 1), (65537, 1), (22253377, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_22253377
  · change (23 : ZMod 39459940863135545571881811841)^39459940863135545571881811840 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 39459940863135545571881811841) (b := 23) (e := 19729970431567772785940905920)
        (c := 39459940863135545571881811840) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 39459940863135545571881811841) (b := 23) (e := 13153313621045181857293937280)
        (c := 39217345858976652508074178636) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 39459940863135545571881811841) (b := 23) (e := 7891988172627109114376362368)
        (c := 20380168119287385906301143989) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 39459940863135545571881811841) (b := 23) (e := 5637134409019363653125973120)
        (c := 13380944174232866041095229720) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 39459940863135545571881811841) (b := 23) (e := 3035380066395041967067831680)
        (c := 24745956665057359303134273624) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 39459940863135545571881811841) (b := 23) (e := 2321172991949149739522459520)
        (c := 9184356594572997438725056611) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 39459940863135545571881811841) (b := 23) (e := 406803514052943768782286720)
        (c := 4114705258024739740005425002) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 39459940863135545571881811841) (b := 23) (e := 204455652140598681719594880)
        (c := 15666056825064694354548227679) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 39459940863135545571881811841) (b := 23) (e := 163734194452844587435194240)
        (c := 14089849546075145621943352980) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 39459940863135545571881811841) (b := 23) (e := 58632898756516412439646080)
        (c := 8813390274325502539643483010) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 39459940863135545571881811841) (b := 23) (e := 602101726706067497320320)
        (c := 7728550258037527879866018562) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 39459940863135545571881811841) (b := 23) (e := 1773211358578769665920)
        (c := 2059565084969888498130179539) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_78919881726271091143763623681 : Nat.Prime 78919881726271091143763623681 := by
  refine lucas_from_factors 78919881726271091143763623681 47 [(2, 8), (3, 2), (5, 1), (7, 1), (13, 1), (17, 1), (97, 1), (193, 1), (241, 1), (673, 1), (65537, 1), (22253377, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_22253377
  · change (47 : ZMod 78919881726271091143763623681)^78919881726271091143763623680 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 78919881726271091143763623681) (b := 47) (e := 39459940863135545571881811840)
        (c := 78919881726271091143763623680) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 78919881726271091143763623681) (b := 47) (e := 26306627242090363714587874560)
        (c := 8214642464917845850339246354) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 78919881726271091143763623681) (b := 47) (e := 15783976345254218228752724736)
        (c := 31854139748206241317368478197) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 78919881726271091143763623681) (b := 47) (e := 11274268818038727306251946240)
        (c := 21302793566101981363153694503) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 78919881726271091143763623681) (b := 47) (e := 6070760132790083934135663360)
        (c := 78919881726271090044251995905) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 78919881726271091143763623681) (b := 47) (e := 4642345983898299479044919040)
        (c := 39535619060177055188489950195) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 78919881726271091143763623681) (b := 47) (e := 813607028105887537564573440)
        (c := 51697113434694986693332778386) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 78919881726271091143763623681) (b := 47) (e := 408911304281197363439189760)
        (c := 48743744806705915190953386915) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 78919881726271091143763623681) (b := 47) (e := 327468388905689174870388480)
        (c := 76946074205182011108173878933) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 78919881726271091143763623681) (b := 47) (e := 117265797513032824879292160)
        (c := 39595816621489989450750861552) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 78919881726271091143763623681) (b := 47) (e := 1204203453412134994640640)
        (c := 62084221376730397287934025095) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 78919881726271091143763623681) (b := 47) (e := 3546422717157539331840)
        (c := 28547152273361814519905640550) (by decide) (by reduce_mod_char)

end OMA.Core3E764.SmallCollisionPrimes

/- Component: SmallCollisionCases.lean -/
/-!
# Eleven literal-balance collision cases in the exponent-764 branch

These eleven cases make no full UPN target or novelty claim.
Ten paths are credited to, note 246107; q=13 was independently reconstructed.
Generic forcing, odd-multiple, and collision proofs below are copied from, PR45805, head ade4feb01d9d7f4469ca3549a744d986c2914e2d,
blob 330babe0b21be1ece3d90c46bee4a02a35392366, with only the namespace/imports changed
and the unused square_successor helper omitted. The arithmetic certificates
are separate, in SmallCollisionPrimes. No IsUnitaryPerfect adapter is asserted.
-/

namespace OMA.Core3E764.SmallCollisionCases
open Finset OMA.Core3E764.SmallCollisionPrimes
open scoped BigOperators
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem prime_mem_rhs {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ 2^(m+1)*3^e*∏ p ∈ P, p) : r ∈ P := by
  rcases (Nat.Prime.dvd_mul hr).mp hd with ht | hp
  · rcases (Nat.Prime.dvd_mul hr).mp ht with ht | ht
    · exact (hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow ht))).elim
    · exact (hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow ht))).elim
  · obtain ⟨p, hp, hp'⟩ := (Prime.dvd_finsetProd_iff hr.prime (fun p : ℕ => p)).mp hp
    exact ((Nat.prime_dvd_prime_iff_eq hr (hP p hp)).mp hp').symm ▸ hp
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem force_from_left {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1)) : r ∈ P :=
  prime_mem_rhs hP hr hr2 hr3 (hE ▸ hd)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem force_from_two {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ 2^m+1) : r ∈ P :=
  force_from_left hP hE hr hr2 hr3 ((hd.mul_right _).mul_right _)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem force_from_three {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ 1+3^e) : r ∈ P :=
  force_from_left hP hE hr hr2 hr3 ((hd.mul_left _).mul_right _)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem force_from_child {m e r p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hp : p ∈ P) (hd : r ∣ p+1) : r ∈ P :=
  force_from_left hP hE hr hr2 hr3
    ((hd.trans (Finset.dvd_prod_of_mem (fun x => x+1) hp)).mul_left _)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem square_in_left {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hleft : r*r ∣ (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1)) : False := by
  have hright : r*r ∣ 2^(m+1)*3^e*∏ p ∈ P, p := hE ▸ hleft
  have hrP := force_from_left hP hE hr hr2 hr3 ((dvd_mul_right r r).trans hleft)
  rw [← Finset.mul_prod_erase P (fun p : ℕ => p) hrP] at hright
  have hcancel : r*r ∣ r * (2^(m+1)*3^e*∏ p ∈ P.erase r, p) := by
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hright
  have hErase : r ∈ P.erase r := prime_mem_rhs
    (fun p hp => hP p (Finset.mem_of_mem_erase hp)) hr hr2 hr3
    (Nat.dvd_of_mul_dvd_mul_left hr.pos hcancel)
  exact Finset.notMem_erase r P hErase
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem collision {m e r a b : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b) (hda : r ∣ a+1) (hdb : r ∣ b+1) : False := by
  have hPair : ({a,b} : Finset ℕ) ⊆ P := by simp [Finset.insert_subset_iff, ha, hb]
  have hDiv : (a+1)*(b+1) ∣ ∏ p ∈ P, (p+1) := by
    simpa only [Finset.prod_pair hne] using
      (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) hPair)
  exact square_in_left hP hE hr hr2 hr3 (((mul_dvd_mul hda hdb).trans hDiv).mul_left _)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem dvd_pow_add_one_of_odd_multiple {b d m r : ℕ}
    (hm : m % (2*d) = d) (hr : r ∣ b^d+1) : r ∣ b^m+1 := by
  have hIndex : m = d * (2*(m/(2*d))+1) := by
    have h := Nat.mod_add_div m (2*d)
    rw [hm] at h
    calc
      m = d + (2*d)*(m/(2*d)) := h.symm
      _ = d * (2*(m/(2*d))+1) := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm d 2, Nat.add_comm]
  have hOdd : Odd (2*(m/(2*d))+1) := ⟨m/(2*d), rfl⟩
  have hDiv : b^d+1 ∣ b^m+1 := by
    rw [hIndex, pow_mul]
    simpa only [one_pow] using hOdd.nat_add_dvd_pow_add_pow (x := b^d) (y := 1)
  exact hr.trans hDiv
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem force_41 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (he : e % 8 = 4) : 41 ∈ P :=
  force_from_three hP hE (by norm_num) (by decide) (by decide) (by
    rw [Nat.add_comm]
    exact dvd_pow_add_one_of_odd_multiple (d := 4) he ⟨2, rfl⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem force_43 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hm : m % 16 = 8) : 43 ∈ P := by
  have p257 : 257 ∈ P := force_from_two hP hE (by norm_num) (by decide) (by decide)
    (dvd_pow_add_one_of_odd_multiple (d := 8) hm ⟨1, rfl⟩)
  exact force_from_child hP hE (by norm_num) (by decide) (by decide) p257 ⟨6, rfl⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem force_root {m e D Q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hm : m % (2*D) = D) (hQ : Q.Prime) (hQ2 : Q ≠ 2) (hQ3 : Q ≠ 3)
    (hmod : (2 : ZMod Q)^D + 1 = 0) : Q ∈ P := by
  have hd : Q ∣ 2^D+1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact hmod
  exact force_from_two hP hE hQ hQ2 hQ3 (dvd_pow_add_one_of_odd_multiple hm hd)

section Cases
variable {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
  (hE : (2^a+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(a+1)*3^e*∏ p ∈ P, p)
include hP hE
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem exclude_q5 (hD : a % 80 = 40) : False := by
  have p4278255361 : 4278255361 ∈ P := force_root (D := 40) hP hE hD
    prime_4278255361 (by decide) (by decide) (by reduce_mod_char)
  have p2139127681 : 2139127681 ∈ P := force_from_child hP hE prime_2139127681
    (by decide) (by decide) p4278255361 ⟨2, rfl⟩
  have p101 : 101 ∈ P := force_from_child hP hE (by norm_num)
    (by decide) (by decide) p2139127681 ⟨21179482, rfl⟩
  have p10589741 : 10589741 ∈ P := force_from_child hP hE prime_10589741
    (by decide) (by decide) p2139127681 ⟨202, rfl⟩
  exact collision hP hE (r := 17) (by norm_num) (by decide) (by decide)
    p101 p10589741 (by decide) ⟨6, rfl⟩ ⟨622926, rfl⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem exclude_q11 (hD : a % 176 = 88) : False := by
  have p119782433 : 119782433 ∈ P := force_root (D := 88) hP hE hD
    prime_119782433 (by decide) (by decide) (by reduce_mod_char)
  have p257 : 257 ∈ P := force_root (D := 88) hP hE hD
    (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  exact collision hP hE (r := 43) (by norm_num) (by decide) (by decide)
    p257 p119782433 (by decide) ⟨6, rfl⟩ ⟨2785638, rfl⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem exclude_q17 (he : e % 8 = 4) (hD : a % 272 = 136) : False := by
  have p2368179743873 : 2368179743873 ∈ P := force_root (D := 136) hP hE hD
    prime_2368179743873 (by decide) (by decide) (by reduce_mod_char)
  exact collision hP hE (r := 7) (by norm_num) (by decide) (by decide)
    (force_41 hP hE he) p2368179743873 (by decide) ⟨6, rfl⟩ ⟨338311391982, rfl⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem exclude_q23 (he : e % 8 = 4) (hD : a % 368 = 184) : False := by
  have p43717618369 : 43717618369 ∈ P := force_root (D := 184) hP hE hD
    prime_43717618369 (by decide) (by decide) (by reduce_mod_char)
  have p937 : 937 ∈ P := force_from_child hP hE (by norm_num)
    (by decide) (by decide) p43717618369 ⟨46657010, rfl⟩
  exact collision hP hE (r := 7) (by norm_num) (by decide) (by decide)
    (force_41 hP hE he) p937 (by decide) ⟨6, rfl⟩ ⟨134, rfl⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem exclude_q47 (he : e % 8 = 4) (hD : a % 752 = 376) : False := by
  have p3308801 : 3308801 ∈ P := force_root (D := 376) hP hE hD
    prime_3308801 (by decide) (by decide) (by reduce_mod_char)
  exact collision hP hE (r := 7) (by norm_num) (by decide) (by decide)
    (force_41 hP hE he) p3308801 (by decide) ⟨6, rfl⟩ ⟨472686, rfl⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem exclude_q71 (hD : a % 1136 = 568) : False := by
  have p14254355329 : 14254355329 ∈ P := force_root (D := 568) hP hE hD
    prime_14254355329 (by decide) (by decide) (by reduce_mod_char)
  have p179 : 179 ∈ P := force_from_child hP hE (by norm_num)
    (by decide) (by decide) p14254355329 ⟨79633270, rfl⟩
  exact collision hP hE (r := 5) (by norm_num) (by decide) (by decide)
    p14254355329 p179 (by decide) ⟨2850871066, rfl⟩ ⟨36, rfl⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem exclude_q79 (he : e % 8 = 4) (hD : a % 1264 = 632) : False := by
  have p286297736737 : 286297736737 ∈ P := force_root (D := 632) hP hE hD
    prime_286297736737 (by decide) (by decide) (by reduce_mod_char)
  have p13 : 13 ∈ P := force_from_child hP hE (by norm_num)
    (by decide) (by decide) p286297736737 ⟨22022902826, rfl⟩
  exact collision hP hE (r := 7) (by norm_num) (by decide) (by decide)
    (force_41 hP hE he) p13 (by decide) ⟨6, rfl⟩ ⟨2, rfl⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem exclude_q101 (he : e % 8 = 4) (hD : a % 1616 = 808) : False := by
  have p203617 : 203617 ∈ P := force_root (D := 808) hP hE hD
    prime_203617 (by decide) (by decide) (by reduce_mod_char)
  have p1669 : 1669 ∈ P := force_from_child hP hE (by norm_num)
    (by decide) (by decide) p203617 ⟨122, rfl⟩
  have p167 : 167 ∈ P := force_from_child hP hE (by norm_num)
    (by decide) (by decide) p1669 ⟨10, rfl⟩
  exact collision hP hE (r := 7) (by norm_num) (by decide) (by decide)
    (force_41 hP hE he) p167 (by decide) ⟨6, rfl⟩ ⟨24, rfl⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem exclude_q107 (hD : a % 1712 = 856) : False := by
  have p1489441 : 1489441 ∈ P := force_root (D := 856) hP hE hD
    prime_1489441 (by decide) (by decide) (by reduce_mod_char)
  have p744721 : 744721 ∈ P := force_from_child hP hE prime_744721
    (by decide) (by decide) p1489441 ⟨2, rfl⟩
  have hm : a % 16 = 8 := by omega
  exact collision hP hE (r := 11) (by norm_num) (by decide) (by decide)
    (force_43 hP hE hm) p744721 (by decide) ⟨4, rfl⟩ ⟨67702, rfl⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem exclude_q127 (he : e % 8 = 4) (hD : a % 2032 = 1016) : False := by
  have p131101681409 : 131101681409 ∈ P := force_root (D := 1016) hP hE hD
    prime_131101681409 (by decide) (by decide) (by reduce_mod_char)
  exact collision hP hE (r := 7) (by norm_num) (by decide) (by decide)
    (force_41 hP hE he) p131101681409 (by decide) ⟨6, rfl⟩ ⟨18728811630, rfl⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem exclude_q13 (hD : a % 208 = 104) : False := by
  have p0 : 78919881726271091143763623681 ∈ P := force_root (D := 104) hP hE hD
    prime_78919881726271091143763623681 (by decide) (by decide) (by reduce_mod_char)
  have p1 : 39459940863135545571881811841 ∈ P := force_from_child hP hE
    prime_39459940863135545571881811841 (by decide) (by decide) p0 ⟨2, rfl⟩
  have p2 : 19729970431567772785940905921 ∈ P := force_from_child hP hE
    prime_19729970431567772785940905921 (by decide) (by decide) p1 ⟨2, rfl⟩
  have p3 : 9864985215783886392970452961 ∈ P := force_from_child hP hE
    prime_9864985215783886392970452961 (by decide) (by decide) p2 ⟨2, rfl⟩
  have hm : a % 16 = 8 := by omega
  exact collision hP hE (r := 11) (by norm_num) (by decide) (by decide)
    (force_43 hP hE hm) p3 (by decide) ⟨4, rfl⟩ ⟨896816837798535126633677542, rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- Eleven collision cases under the literal prime balance. -/
theorem small_prime_collision {q : ℕ} (he : e % 8 = 4)
    (hq : q ∈ ({5, 11, 13, 17, 23, 47, 71, 79, 101, 107, 127} : Finset ℕ))
    (ha : a % (16*q) = 8*q) : False := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_q5 hP hE ha
  · exact exclude_q11 hP hE ha
  · exact exclude_q13 hP hE ha
  · exact exclude_q17 hP hE he ha
  · exact exclude_q23 hP hE he ha
  · exact exclude_q47 hP hE he ha
  · exact exclude_q71 hP hE ha
  · exact exclude_q79 hP hE he ha
  · exact exclude_q101 hP hE he ha
  · exact exclude_q107 hP hE ha
  · exact exclude_q127 hP hE he ha

end Cases
end OMA.Core3E764.SmallCollisionCases

/- Component: AdditionalCollisionPrimes.lean -/
/-!
Additional exact Lucas certificates for q = 41, 59, 73, 83, 109, 113.
FactorDB supplied factor hints; every primality assertion is proved recursively.
The Lucas wrapper is copied from the checked SmallCollisionPrimes module.
No full-target or kernel-check claim is made by this generated draft.
-/
namespace OMA.Core3E764.AdditionalCollisionPrimes
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) :
    (c : ZMod p) ≠ 1 := by
  intro he
  exact h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using he))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem pow_ne_one {p b e c : ℕ} (hc : c % p ≠ 1 % p)
    (he : (b : ZMod p)^e = (c : ZMod p)) : (b : ZMod p)^e ≠ 1 := by
  rw [he]
  exact zmod_ne_one hc
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem lucas_from_factors (n b : ℕ) (fs : List (ℕ × ℕ))
    (hfac : n - 1 = (fs.map (fun pe => pe.1 ^ pe.2)).prod)
    (hp : ∀ pe ∈ fs, Nat.Prime pe.1)
    (hfull : (b : ZMod n)^(n-1) = 1)
    (htests : ∀ pe ∈ fs, (b : ZMod n)^((n-1)/pe.1) ≠ 1) : n.Prime := by
  refine lucas_primality n (b : ZMod n) hfull ?_
  intro q hq hd
  rw [hfac] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp hx
  have heq : q = pe.1 :=
    (Nat.prime_dvd_prime_iff_eq hq (hp pe hpe)).mp (hq.dvd_of_dvd_pow hqx)
  subst q
  exact htests pe hpe
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in


theorem prime_140627 : Nat.Prime 140627 := by norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_209333 : Nat.Prime 209333 := by norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_211213 : Nat.Prime 211213 := by norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_356299 : Nat.Prime 356299 := by norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_603131 : Nat.Prime 603131 := by norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_699157 : Nat.Prime 699157 := by norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_1071241 : Nat.Prime 1071241 := by norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_1429249 : Nat.Prime 1429249 := by norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_2607359 : Nat.Prime 2607359 := by norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_2643581 : Nat.Prime 2643581 := by norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_4443181 : Nat.Prime 4443181 := by norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_12062621 : Nat.Prime 12062621 := by
  refine lucas_from_factors 12062621 2 [(2, 2), (5, 1), (603131, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_603131
  · change (2 : ZMod 12062621)^12062620 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · exact pow_ne_one (p := 12062621) (b := 2) (e := 6031310)
        (c := 12062620) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 12062621) (b := 2) (e := 2412524)
        (c := 1155852) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 12062621) (b := 2) (e := 20)
        (c := 1048576) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_15751691 : Nat.Prime 15751691 := by
  refine lucas_from_factors 15751691 2 [(2, 1), (5, 1), (17, 1), (92657, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (2 : ZMod 15751691)^15751690 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 15751691) (b := 2) (e := 7875845)
        (c := 15751690) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 15751691) (b := 2) (e := 3150338)
        (c := 10603073) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 15751691) (b := 2) (e := 926570)
        (c := 1972991) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 15751691) (b := 2) (e := 170)
        (c := 6753964) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_19576397 : Nat.Prime 19576397 := by
  refine lucas_from_factors 19576397 2 [(2, 2), (7, 1), (699157, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_699157
  · change (2 : ZMod 19576397)^19576396 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · exact pow_ne_one (p := 19576397) (b := 2) (e := 9788198)
        (c := 19576396) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 19576397) (b := 2) (e := 2796628)
        (c := 2223235) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 19576397) (b := 2) (e := 28)
        (c := 13942295) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_31722973 : Nat.Prime 31722973 := by
  refine lucas_from_factors 31722973 5 [(2, 2), (3, 1), (2643581, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2643581
  · change (5 : ZMod 31722973)^31722972 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · exact pow_ne_one (p := 31722973) (b := 5) (e := 15861486)
        (c := 31722972) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 31722973) (b := 5) (e := 10574324)
        (c := 6148664) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 31722973) (b := 5) (e := 12)
        (c := 22079814) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_231388057 : Nat.Prime 231388057 := by
  refine lucas_from_factors 231388057 5 [(2, 3), (3, 3), (1071241, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1071241
  · change (5 : ZMod 231388057)^231388056 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · exact pow_ne_one (p := 231388057) (b := 5) (e := 115694028)
        (c := 231388056) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 231388057) (b := 5) (e := 77129352)
        (c := 112171281) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 231388057) (b := 5) (e := 216)
        (c := 57968207) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_284152397 : Nat.Prime 284152397 := by
  refine lucas_from_factors 284152397 2 [(2, 2), (11, 1), (23, 1), (61, 1), (4603, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (2 : ZMod 284152397)^284152396 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 284152397) (b := 2) (e := 142076198)
        (c := 284152396) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 284152397) (b := 2) (e := 25832036)
        (c := 16882648) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 284152397) (b := 2) (e := 12354452)
        (c := 254034255) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 284152397) (b := 2) (e := 4658236)
        (c := 229533790) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 284152397) (b := 2) (e := 61732)
        (c := 193554329) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_939322073 : Nat.Prime 939322073 := by
  refine lucas_from_factors 939322073 3 [(2, 3), (13, 1), (31, 1), (47, 1), (6199, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (3 : ZMod 939322073)^939322072 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 939322073) (b := 3) (e := 469661036)
        (c := 939322072) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 939322073) (b := 3) (e := 72255544)
        (c := 788968313) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 939322073) (b := 3) (e := 30300712)
        (c := 248398974) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 939322073) (b := 3) (e := 19985576)
        (c := 547133769) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 939322073) (b := 3) (e := 151528)
        (c := 337400200) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_2466626023 : Nat.Prime 2466626023 := by
  refine lucas_from_factors 2466626023 5 [(2, 1), (3, 2), (7, 1), (19576397, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_19576397
  · change (5 : ZMod 2466626023)^2466626022 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 2466626023) (b := 5) (e := 1233313011)
        (c := 2466626022) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 2466626023) (b := 5) (e := 822208674)
        (c := 2202296969) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 2466626023) (b := 5) (e := 352375146)
        (c := 2414004568) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 2466626023) (b := 5) (e := 126)
        (c := 176458937) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_33137243899 : Nat.Prime 33137243899 := by
  refine lucas_from_factors 33137243899 2 [(2, 1), (3, 1), (11, 1), (113, 1), (4443181, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4443181
  · change (2 : ZMod 33137243899)^33137243898 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 33137243899) (b := 2) (e := 16568621949)
        (c := 33137243898) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 33137243899) (b := 2) (e := 11045747966)
        (c := 18422866444) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 33137243899) (b := 2) (e := 3012476718)
        (c := 26089263315) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 33137243899) (b := 2) (e := 293249946)
        (c := 9402151728) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 33137243899) (b := 2) (e := 7458)
        (c := 2940881471) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_7898868331807 : Nat.Prime 7898868331807 := by
  refine lucas_from_factors 7898868331807 3 [(2, 1), (3, 1), (41, 1), (113, 1), (284152397, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_284152397
  · change (3 : ZMod 7898868331807)^7898868331806 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 7898868331807) (b := 3) (e := 3949434165903)
        (c := 7898868331806) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 7898868331807) (b := 3) (e := 2632956110602)
        (c := 6980499165513) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 7898868331807) (b := 3) (e := 192655325166)
        (c := 5522702945804) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 7898868331807) (b := 3) (e := 69901489662)
        (c := 4146700210166) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 7898868331807) (b := 3) (e := 27798)
        (c := 92670344028) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_12239719573537 : Nat.Prime 12239719573537 := by
  refine lucas_from_factors 12239719573537 5 [(2, 5), (3, 6), (7, 1), (13, 1), (41, 1), (140627, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_140627
  · change (5 : ZMod 12239719573537)^12239719573536 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 12239719573537) (b := 5) (e := 6119859786768)
        (c := 12239719573536) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 12239719573537) (b := 5) (e := 4079906524512)
        (c := 9858806733279) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 12239719573537) (b := 5) (e := 1748531367648)
        (c := 5872900686124) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 12239719573537) (b := 5) (e := 941516890272)
        (c := 8823581046230) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 12239719573537) (b := 5) (e := 298529745696)
        (c := 6812326238690) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 12239719573537) (b := 5) (e := 87036768)
        (c := 4440558378602) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_84610146641921449 : Nat.Prime 84610146641921449 := by
  refine lucas_from_factors 84610146641921449 14 [(2, 3), (3, 1), (1429249, 1), (2466626023, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1429249
    · exact prime_2466626023
  · change (14 : ZMod 84610146641921449)^84610146641921448 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 84610146641921449) (b := 14) (e := 42305073320960724)
        (c := 84610146641921448) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 84610146641921449) (b := 14) (e := 28203382213973816)
        (c := 22064079393981808) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 84610146641921449) (b := 14) (e := 59199024552)
        (c := 13641884936954848) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 84610146641921449) (b := 14) (e := 34301976)
        (c := 74719707683001508) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_32871186029052837857 : Nat.Prime 32871186029052837857 := by
  refine lucas_from_factors 32871186029052837857 3 [(2, 5), (13, 1), (73, 1), (163, 1), (209333, 1), (31722973, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_209333
    · exact prime_31722973
  · change (3 : ZMod 32871186029052837857)^32871186029052837856 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 32871186029052837857) (b := 3) (e := 16435593014526418928)
        (c := 32871186029052837856) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 32871186029052837857) (b := 3) (e := 2528552771465602912)
        (c := 10844240172637385508) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 32871186029052837857) (b := 3) (e := 450290219576066272)
        (c := 24124097947292484988) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 32871186029052837857) (b := 3) (e := 201663717969649312)
        (c := 1767697993014478811) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 32871186029052837857) (b := 3) (e := 157028208782432)
        (c := 28348540624187498680) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 32871186029052837857) (b := 3) (e := 1036195000672)
        (c := 25445273139286390166) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_46713622955046652949 : Nat.Prime 46713622955046652949 := by
  refine lucas_from_factors 46713622955046652949 2 [(2, 2), (7, 1), (211213, 1), (7898868331807, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_211213
    · exact prime_7898868331807
  · change (2 : ZMod 46713622955046652949)^46713622955046652948 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 46713622955046652949) (b := 2) (e := 23356811477523326474)
        (c := 46713622955046652948) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 46713622955046652949) (b := 2) (e := 6673374707863807564)
        (c := 16594655574771944787) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 46713622955046652949) (b := 2) (e := 221168313290596)
        (c := 23711257157529294641) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 46713622955046652949) (b := 2) (e := 5913964)
        (c := 24169292539599361806) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_3508428556083287152033 : Nat.Prime 3508428556083287152033 := by
  refine lucas_from_factors 3508428556083287152033 5 [(2, 5), (3, 1), (71, 1), (83, 1), (151, 1), (2607359, 1), (15751691, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2607359
    · exact prime_15751691
  · change (5 : ZMod 3508428556083287152033)^3508428556083287152032 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 3508428556083287152033) (b := 5) (e := 1754214278041643576016)
        (c := 3508428556083287152032) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 3508428556083287152033) (b := 5) (e := 1169476185361095717344)
        (c := 803855179214205678374) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 3508428556083287152033) (b := 5) (e := 49414486705398410592)
        (c := 1397128456765026615991) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 3508428556083287152033) (b := 5) (e := 42270223567268519904)
        (c := 1112292351639404050809) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 3508428556083287152033) (b := 5) (e := 23234626199227067232)
        (c := 1088692448692479591914) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 3508428556083287152033) (b := 5) (e := 1345587069553248)
        (c := 1226379721035605012678) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 3508428556083287152033) (b := 5) (e := 222733454845152)
        (c := 1588448535949389350184) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_25342605037666235678081 : Nat.Prime 25342605037666235678081 := by
  refine lucas_from_factors 25342605037666235678081 3 [(2, 7), (5, 1), (59, 1), (41771, 1), (69439, 1), (231388057, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_231388057
  · change (3 : ZMod 25342605037666235678081)^25342605037666235678080 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 25342605037666235678081) (b := 3) (e := 12671302518833117839040)
        (c := 25342605037666235678080) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 25342605037666235678081) (b := 3) (e := 5068521007533247135616)
        (c := 12045453840338671229439) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 25342605037666235678081) (b := 3) (e := 429535678604512469120)
        (c := 25342605036566724050305) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 25342605037666235678081) (b := 3) (e := 606703335751268480)
        (c := 6111894263212213026581) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 25342605037666235678081) (b := 3) (e := 364962125573038720)
        (c := 14472089964485463320930) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 25342605037666235678081) (b := 3) (e := 109524257069440)
        (c := 20984638124727778467482) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_17547835073985096343806660481 : Nat.Prime 17547835073985096343806660481 := by
  refine lucas_from_factors 17547835073985096343806660481 11 [(2, 7), (3, 2), (5, 1), (109, 1), (881, 1), (2687, 1), (356299, 1), (33137243899, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_356299
    · exact prime_33137243899
  · change (11 : ZMod 17547835073985096343806660481)^17547835073985096343806660480 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 17547835073985096343806660481) (b := 11) (e := 8773917536992548171903330240)
        (c := 17547835073985096343806660480) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 17547835073985096343806660481) (b := 11) (e := 5849278357995032114602220160)
        (c := 12844867780222037206157219952) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 17547835073985096343806660481) (b := 11) (e := 3509567014797019268761332096)
        (c := 7604339284110852898290395306) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 17547835073985096343806660481) (b := 11) (e := 160989312605367856365198720)
        (c := 17547835073913038749768732545) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 17547835073985096343806660481) (b := 11) (e := 19918087484659587223390080)
        (c := 7076876944390057871797569075) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 17547835073985096343806660481) (b := 11) (e := 6530642007437698676519040)
        (c := 5199683774697941326256538767) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 17547835073985096343806660481) (b := 11) (e := 49250306832141253115520)
        (c := 15633297874758345545609956107) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 17547835073985096343806660481) (b := 11) (e := 529550228361467520)
        (c := 1987871765185186896019255433) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_10149175069282879921381147267876162392883116313876609 : Nat.Prime 10149175069282879921381147267876162392883116313876609 := by
  refine lucas_from_factors 10149175069282879921381147267876162392883116313876609 17 [(2, 7), (3, 3), (7, 1), (113, 1), (939322073, 1), (84610146641921449, 1), (46713622955046652949, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_939322073
    · exact prime_84610146641921449
    · exact prime_46713622955046652949
  · change (17 : ZMod 10149175069282879921381147267876162392883116313876609)^10149175069282879921381147267876162392883116313876608 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 10149175069282879921381147267876162392883116313876609) (b := 17) (e := 5074587534641439960690573633938081196441558156938304)
        (c := 10149175069282879921381147267876162392883116313876608) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 10149175069282879921381147267876162392883116313876609) (b := 17) (e := 3383058356427626640460382422625387464294372104625536)
        (c := 1632336094870125034235060553456347316300273906928111) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 10149175069282879921381147267876162392883116313876609) (b := 17) (e := 1449882152754697131625878181125166056126159473410944)
        (c := 8433968720724227140367674083063627348576860085770355) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 10149175069282879921381147267876162392883116313876609) (b := 17) (e := 89815708577724601074169444848461614096310763839616)
        (c := 4746273291915382818567497657147409319547293344056940) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 10149175069282879921381147267876162392883116313876609) (b := 17) (e := 10804787155558389525230657778736306128391296)
        (c := 3047513520264492651217717574467040445372038088348610) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 10149175069282879921381147267876162392883116313876609) (b := 17) (e := 119952221714438076347011540181361792)
        (c := 4329989465469753432460698825803160684258442192207272) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 10149175069282879921381147267876162392883116313876609) (b := 17) (e := 217263710824776123994394821809792)
        (c := 9591994084753482858496177339165748404203993010089388) (by decide) (by reduce_mod_char)

end OMA.Core3E764.AdditionalCollisionPrimes

/- Component: AdditionalCollisionCases.lean -/
/-!
# Six further literal-balance collision cases

These are q = 41, 59, 73, 83, 109, 113 from the all-small-primes route
announced by in note246107. The concrete paths were reconstructed
from exact FactorDB hints and independently checked integer arithmetic.
Generic private helpers are copied from the checked SmallCollisionCases,
originally from, PR45805 at
head ade4feb01d9d7f4469ca3549a744d986c2914e2d,
blob 330babe0b21be1ece3d90c46bee4a02a35392366.
The square_successor helper is restored verbatim from that source.
Only q = 41 and q = 73 require e % 8 = 4. These endpoints assume the
literal balance equation; no IsUnitaryPerfect adapter is asserted here.
This generated draft makes no kernel-check or full-target claim.
-/

namespace OMA.Core3E764.AdditionalCollisionCases
open Finset OMA.Core3E764.AdditionalCollisionPrimes
open scoped BigOperators
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem prime_mem_rhs {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ 2^(m+1)*3^e*∏ p ∈ P, p) : r ∈ P := by
  rcases (Nat.Prime.dvd_mul hr).mp hd with ht | hp
  · rcases (Nat.Prime.dvd_mul hr).mp ht with ht | ht
    · exact (hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow ht))).elim
    · exact (hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow ht))).elim
  · obtain ⟨p, hp, hp'⟩ := (Prime.dvd_finsetProd_iff hr.prime (fun p : ℕ => p)).mp hp
    exact ((Nat.prime_dvd_prime_iff_eq hr (hP p hp)).mp hp').symm ▸ hp
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem force_from_left {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1)) : r ∈ P :=
  prime_mem_rhs hP hr hr2 hr3 (hE ▸ hd)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem force_from_two {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ 2^m+1) : r ∈ P :=
  force_from_left hP hE hr hr2 hr3 ((hd.mul_right _).mul_right _)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem force_from_three {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ 1+3^e) : r ∈ P :=
  force_from_left hP hE hr hr2 hr3 ((hd.mul_left _).mul_right _)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem force_from_child {m e r p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hp : p ∈ P) (hd : r ∣ p+1) : r ∈ P :=
  force_from_left hP hE hr hr2 hr3
    ((hd.trans (Finset.dvd_prod_of_mem (fun x => x+1) hp)).mul_left _)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem square_in_left {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hleft : r*r ∣ (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1)) : False := by
  have hright : r*r ∣ 2^(m+1)*3^e*∏ p ∈ P, p := hE ▸ hleft
  have hrP := force_from_left hP hE hr hr2 hr3 ((dvd_mul_right r r).trans hleft)
  rw [← Finset.mul_prod_erase P (fun p : ℕ => p) hrP] at hright
  have hcancel : r*r ∣ r * (2^(m+1)*3^e*∏ p ∈ P.erase r, p) := by
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hright
  have hErase : r ∈ P.erase r := prime_mem_rhs
    (fun p hp => hP p (Finset.mem_of_mem_erase hp)) hr hr2 hr3
    (Nat.dvd_of_mul_dvd_mul_left hr.pos hcancel)
  exact Finset.notMem_erase r P hErase
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem square_successor {m e r q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hq : q ∈ P) (hsq : r*r ∣ q+1) : False :=
  square_in_left hP hE hr hr2 hr3
    ((hsq.trans (Finset.dvd_prod_of_mem (fun p => p+1) hq)).mul_left _)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem collision {m e r a b : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b) (hda : r ∣ a+1) (hdb : r ∣ b+1) : False := by
  have hPair : ({a,b} : Finset ℕ) ⊆ P := by simp [Finset.insert_subset_iff, ha, hb]
  have hDiv : (a+1)*(b+1) ∣ ∏ p ∈ P, (p+1) := by
    simpa only [Finset.prod_pair hne] using
      (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) hPair)
  exact square_in_left hP hE hr hr2 hr3 (((mul_dvd_mul hda hdb).trans hDiv).mul_left _)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem dvd_pow_add_one_of_odd_multiple {b d m r : ℕ}
    (hm : m % (2*d) = d) (hr : r ∣ b^d+1) : r ∣ b^m+1 := by
  have hIndex : m = d * (2*(m/(2*d))+1) := by
    have h := Nat.mod_add_div m (2*d)
    rw [hm] at h
    calc
      m = d + (2*d)*(m/(2*d)) := h.symm
      _ = d * (2*(m/(2*d))+1) := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm d 2, Nat.add_comm]
  have hOdd : Odd (2*(m/(2*d))+1) := ⟨m/(2*d), rfl⟩
  have hDiv : b^d+1 ∣ b^m+1 := by
    rw [hIndex, pow_mul]
    simpa only [one_pow] using hOdd.nat_add_dvd_pow_add_pow (x := b^d) (y := 1)
  exact hr.trans hDiv
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem force_41 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (he : e % 8 = 4) : 41 ∈ P :=
  force_from_three hP hE (by norm_num) (by decide) (by decide) (by
    rw [Nat.add_comm]
    exact dvd_pow_add_one_of_odd_multiple (d := 4) he ⟨2, rfl⟩)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem force_43 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hm : m % 16 = 8) : 43 ∈ P := by
  have p257 : 257 ∈ P := force_from_two hP hE (by norm_num) (by decide) (by decide)
    (dvd_pow_add_one_of_odd_multiple (d := 8) hm ⟨1, rfl⟩)
  exact force_from_child hP hE (by norm_num) (by decide) (by decide) p257 ⟨6, rfl⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem force_root {m e D Q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hm : m % (2*D) = D) (hQ : Q.Prime) (hQ2 : Q ≠ 2) (hQ3 : Q ≠ 3)
    (hmod : (2 : ZMod Q)^D + 1 = 0) : Q ∈ P := by
  have hd : Q ∣ 2^D+1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact hmod
  exact force_from_two hP hE hQ hQ2 hQ3 (dvd_pow_add_one_of_odd_multiple hm hd)

section Cases
variable {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
  (hE : (2^a+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(a+1)*3^e*∏ p ∈ P, p)
include hP hE
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem exclude_q41 (he : e % 8 = 4) (hD : a % 656 = 328) : False := by
  have p12239719573537 : 12239719573537 ∈ P := force_root (D := 328) hP hE hD
    prime_12239719573537 (by decide) (by decide) (by reduce_mod_char)
  have p83 : 83 ∈ P := force_from_child hP hE (by norm_num)
    (by decide) (by decide) p12239719573537 ⟨147466500886, rfl⟩
  exact collision hP hE (r := 7) (by norm_num) (by decide) (by decide)
    (force_41 hP hE he) p83 (by decide) ⟨6, rfl⟩ ⟨12, rfl⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem exclude_q59 (hD : a % 944 = 472) : False := by
  have p25342605037666235678081 : 25342605037666235678081 ∈ P :=
    force_root (D := 472) hP hE hD
      prime_25342605037666235678081 (by decide) (by decide) (by reduce_mod_char)
  have p673 : 673 ∈ P := force_from_child hP hE (by norm_num)
    (by decide) (by decide) p25342605037666235678081 ⟨37656173904407482434, rfl⟩
  have p337 : 337 ∈ P := force_from_child hP hE (by norm_num)
    (by decide) (by decide) p673 ⟨2, rfl⟩
  exact square_successor hP hE (r := 13) (by norm_num) (by decide) (by decide)
    p337 ⟨2, rfl⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem exclude_q73 (he : e % 8 = 4) (hD : a % 1168 = 584) : False := by
  have p32871186029052837857 : 32871186029052837857 ∈ P :=
    force_root (D := 584) hP hE hD
      prime_32871186029052837857 (by decide) (by decide) (by reduce_mod_char)
  exact collision hP hE (r := 7) (by norm_num) (by decide) (by decide)
    (force_41 hP hE he) p32871186029052837857 (by decide)
    ⟨6, rfl⟩ ⟨4695883718436119694, rfl⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem exclude_q83 (hD : a % 1328 = 664) : False := by
  have p3508428556083287152033 : 3508428556083287152033 ∈ P :=
    force_root (D := 664) hP hE hD
      prime_3508428556083287152033 (by decide) (by decide) (by reduce_mod_char)
  have p12062621 : 12062621 ∈ P := force_from_child hP hE prime_12062621
    (by decide) (by decide) p3508428556083287152033 ⟨290851263260554, rfl⟩
  have hm : a % 16 = 8 := by omega
  exact collision hP hE (r := 11) (by norm_num) (by decide) (by decide)
    (force_43 hP hE hm) p12062621 (by decide) ⟨4, rfl⟩ ⟨1096602, rfl⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem exclude_q109 (hD : a % 1744 = 872) : False := by
  have p17547835073985096343806660481 : 17547835073985096343806660481 ∈ P :=
    force_root (D := 872) hP hE hD
      prime_17547835073985096343806660481 (by decide) (by decide) (by reduce_mod_char)
  have hm : a % 16 = 8 := by omega
  exact collision hP hE (r := 11) (by norm_num) (by decide) (by decide)
    (force_43 hP hE hm) p17547835073985096343806660481 (by decide)
    ⟨4, rfl⟩ ⟨1595257733998645122164241862, rfl⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem exclude_q113 (hD : a % 1808 = 904) : False := by
  have p10149175069282879921381147267876162392883116313876609 :
      10149175069282879921381147267876162392883116313876609 ∈ P :=
    force_root (D := 904) hP hE hD
      prime_10149175069282879921381147267876162392883116313876609
      (by decide) (by decide) (by reduce_mod_char)
  have p65089 : 65089 ∈ P := force_root (D := 904) hP hE hD
    (by norm_num) (by decide) (by decide) (by reduce_mod_char)
  exact collision hP hE (r := 5) (by norm_num) (by decide) (by decide)
    p10149175069282879921381147267876162392883116313876609 p65089 (by decide)
    ⟨2029835013856575984276229453575232478576623262775322, rfl⟩ ⟨13018, rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- Six additional collision cases under the literal prime balance. -/
theorem additional_prime_collision {q : ℕ} (he : e % 8 = 4)
    (hq : q ∈ ({41, 59, 73, 83, 109, 113} : Finset ℕ))
    (ha : a % (16*q) = 8*q) : False := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude_q41 hP hE he ha
  · exact exclude_q59 hP hE ha
  · exact exclude_q73 hP hE he ha
  · exact exclude_q83 hP hE ha
  · exact exclude_q109 hP hE ha
  · exact exclude_q113 hP hE ha

end Cases
end OMA.Core3E764.AdditionalCollisionCases

/- Component: LastCollisionPrimes.lean -/
/-!
# Prime certificates for the q=53 and q=61 collision paths

These are finite arithmetic certificates, not a
full unitary-perfect target proof. The cases were claimed by in desk
note 246107; the exact paths and recursive Lucas data were independently
reconstructed here. The q=53 final parents 1129 and 38298709 were prior shared hints.
FactorDB was used only for factor hints. Exact products and all Lucas tests
were replayed with Python arbitrary-precision integers before generation.
The list-factor Lucas adapter below is copied from checked SmallCollisionPrimes.
Only the dependency graph for these two cases is retained. Terminal primes
at most 100000 use norm_num; all larger endpoints use explicit Lucas certificates.
-/

namespace OMA.Core3E764.LastCollisionPrimes
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) :
    (c : ZMod p) ≠ 1 := by
  intro he
  exact h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using he))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem pow_ne_one {p b e c : ℕ} (hc : c % p ≠ 1 % p)
    (he : (b : ZMod p)^e = (c : ZMod p)) : (b : ZMod p)^e ≠ 1 := by
  rw [he]
  exact zmod_ne_one hc
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem lucas_from_factors (n b : ℕ) (fs : List (ℕ × ℕ))
    (hfac : n - 1 = (fs.map (fun pe => pe.1 ^ pe.2)).prod)
    (hp : ∀ pe ∈ fs, Nat.Prime pe.1)
    (hfull : (b : ZMod n)^(n-1) = 1)
    (htests : ∀ pe ∈ fs, (b : ZMod n)^((n-1)/pe.1) ≠ 1) : n.Prime := by
  refine lucas_primality n (b : ZMod n) hfull ?_
  intro q hq hd
  rw [hfac] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp hx
  have heq : q = pe.1 :=
    (Nat.prime_dvd_prime_iff_eq hq (hp pe hpe)).mp (hq.dvd_of_dvd_pow hqx)
  subst q
  exact htests pe hpe
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in


theorem prime_214457 : Nat.Prime 214457 := by norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_647617 : Nat.Prime 647617 := by norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_1742677 : Nat.Prime 1742677 := by norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_2054113 : Nat.Prime 2054113 := by norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_2371351 : Nat.Prime 2371351 := by norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_2690041 : Nat.Prime 2690041 := by norm_num
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_10272247 : Nat.Prime 10272247 := by
  refine lucas_from_factors 10272247 3 [(2, 1), (3, 1), (83, 1), (20627, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (3 : ZMod 10272247)^10272246 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 10272247) (b := 3) (e := 5136123)
        (c := 10272246) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 10272247) (b := 3) (e := 3424082)
        (c := 3129891) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 10272247) (b := 3) (e := 123762)
        (c := 1809443) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 10272247) (b := 3) (e := 498)
        (c := 503901) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_11795239 : Nat.Prime 11795239 := by
  refine lucas_from_factors 11795239 6 [(2, 1), (3, 2), (7, 1), (13, 1), (19, 1), (379, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (6 : ZMod 11795239)^11795238 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 11795239) (b := 6) (e := 5897619)
        (c := 11795238) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 11795239) (b := 6) (e := 3931746)
        (c := 1712267) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 11795239) (b := 6) (e := 1685034)
        (c := 8821850) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 11795239) (b := 6) (e := 907326)
        (c := 6963854) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 11795239) (b := 6) (e := 620802)
        (c := 2625794) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 11795239) (b := 6) (e := 31122)
        (c := 11443086) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_20597041 : Nat.Prime 20597041 := by
  refine lucas_from_factors 20597041 7 [(2, 4), (3, 2), (5, 1), (28607, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (7 : ZMod 20597041)^20597040 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 20597041) (b := 7) (e := 10298520)
        (c := 20597040) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 20597041) (b := 7) (e := 6865680)
        (c := 4532667) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 20597041) (b := 7) (e := 4119408)
        (c := 15176391) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 20597041) (b := 7) (e := 720)
        (c := 17670784) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_24649357 : Nat.Prime 24649357 := by
  refine lucas_from_factors 24649357 2 [(2, 2), (3, 1), (2054113, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2054113
  · change (2 : ZMod 24649357)^24649356 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · exact pow_ne_one (p := 24649357) (b := 2) (e := 12324678)
        (c := 24649356) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 24649357) (b := 2) (e := 8216452)
        (c := 17457575) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 24649357) (b := 2) (e := 12)
        (c := 4096) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_30237091 : Nat.Prime 30237091 := by
  refine lucas_from_factors 30237091 2 [(2, 1), (3, 1), (5, 1), (13, 1), (31, 1), (41, 1), (61, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (2 : ZMod 30237091)^30237090 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 30237091) (b := 2) (e := 15118545)
        (c := 30237090) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 30237091) (b := 2) (e := 10079030)
        (c := 16078610) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 30237091) (b := 2) (e := 6047418)
        (c := 13825399) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 30237091) (b := 2) (e := 2325930)
        (c := 8849624) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 30237091) (b := 2) (e := 975390)
        (c := 14019604) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 30237091) (b := 2) (e := 737490)
        (c := 3003114) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 30237091) (b := 2) (e := 495690)
        (c := 12806637) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_38298709 : Nat.Prime 38298709 := by
  refine lucas_from_factors 38298709 18 [(2, 2), (3, 2), (7, 1), (379, 1), (401, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (18 : ZMod 38298709)^38298708 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 38298709) (b := 18) (e := 19149354)
        (c := 38298708) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 38298709) (b := 18) (e := 12766236)
        (c := 37617485) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 38298709) (b := 18) (e := 5471244)
        (c := 5781513) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 38298709) (b := 18) (e := 101052)
        (c := 7543208) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 38298709) (b := 18) (e := 95508)
        (c := 13494944) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_41088989 : Nat.Prime 41088989 := by
  refine lucas_from_factors 41088989 2 [(2, 2), (10272247, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl
    · norm_num
    · exact prime_10272247
  · change (2 : ZMod 41088989)^41088988 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl
    · exact pow_ne_one (p := 41088989) (b := 2) (e := 20544494)
        (c := 41088988) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 41088989) (b := 2) (e := 4)
        (c := 16) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_59593691 : Nat.Prime 59593691 := by
  refine lucas_from_factors 59593691 2 [(2, 1), (5, 1), (13, 1), (19, 1), (23, 1), (1049, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (2 : ZMod 59593691)^59593690 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 59593691) (b := 2) (e := 29796845)
        (c := 59593690) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 59593691) (b := 2) (e := 11918738)
        (c := 49171830) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 59593691) (b := 2) (e := 4584130)
        (c := 25248814) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 59593691) (b := 2) (e := 3136510)
        (c := 28356725) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 59593691) (b := 2) (e := 2591030)
        (c := 48240040) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 59593691) (b := 2) (e := 56810)
        (c := 39607565) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_212312431 : Nat.Prime 212312431 := by
  refine lucas_from_factors 212312431 3 [(2, 1), (3, 2), (5, 1), (11, 1), (214457, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_214457
  · change (3 : ZMod 212312431)^212312430 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 212312431) (b := 3) (e := 106156215)
        (c := 212312430) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 212312431) (b := 3) (e := 70770810)
        (c := 46745482) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 212312431) (b := 3) (e := 42462486)
        (c := 112203156) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 212312431) (b := 3) (e := 19301130)
        (c := 190459739) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 212312431) (b := 3) (e := 990)
        (c := 111031079) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_23913791599 : Nat.Prime 23913791599 := by
  refine lucas_from_factors 23913791599 3 [(2, 1), (3, 1), (97, 1), (41088989, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_41088989
  · change (3 : ZMod 23913791599)^23913791598 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 23913791599) (b := 3) (e := 11956895799)
        (c := 23913791598) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 23913791599) (b := 3) (e := 7971263866)
        (c := 7534489922) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 23913791599) (b := 3) (e := 246533934)
        (c := 6905936498) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 23913791599) (b := 3) (e := 582)
        (c := 2423875703) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_30003977429 : Nat.Prime 30003977429 := by
  refine lucas_from_factors 30003977429 2 [(2, 2), (107, 1), (1051, 1), (66701, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (2 : ZMod 30003977429)^30003977428 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 30003977429) (b := 2) (e := 15001988714)
        (c := 30003977428) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 30003977429) (b := 2) (e := 280411004)
        (c := 25371585421) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 30003977429) (b := 2) (e := 28548028)
        (c := 1505153919) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 30003977429) (b := 2) (e := 449828)
        (c := 10441240786) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_132025508897 : Nat.Prime 132025508897 := by
  refine lucas_from_factors 132025508897 3 [(2, 5), (43, 1), (1187, 1), (80833, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (3 : ZMod 132025508897)^132025508896 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 132025508897) (b := 3) (e := 66012754448)
        (c := 132025508896) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 132025508897) (b := 3) (e := 3070360672)
        (c := 63945542772) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 132025508897) (b := 3) (e := 111226208)
        (c := 13123573493) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 132025508897) (b := 3) (e := 1633312)
        (c := 117755555055) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_205719441953 : Nat.Prime 205719441953 := by
  refine lucas_from_factors 205719441953 3 [(2, 5), (2711, 1), (2371351, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_2371351
  · change (3 : ZMod 205719441953)^205719441952 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · exact pow_ne_one (p := 205719441953) (b := 3) (e := 102859720976)
        (c := 205719441952) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 205719441953) (b := 3) (e := 75883232)
        (c := 4273560570) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 205719441953) (b := 3) (e := 86752)
        (c := 10834566385) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_7070469846317 : Nat.Prime 7070469846317 := by
  refine lucas_from_factors 7070469846317 2 [(2, 2), (85819, 1), (20597041, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_20597041
  · change (2 : ZMod 7070469846317)^7070469846316 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · exact pow_ne_one (p := 7070469846317) (b := 2) (e := 3535234923158)
        (c := 7070469846316) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 7070469846317) (b := 2) (e := 82388164)
        (c := 2028086298341) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 7070469846317) (b := 2) (e := 343276)
        (c := 1261231781738) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_29039512946627 : Nat.Prime 29039512946627 := by
  refine lucas_from_factors 29039512946627 2 [(2, 1), (7, 1), (13, 2), (7043, 1), (1742677, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1742677
  · change (2 : ZMod 29039512946627)^29039512946626 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 29039512946627) (b := 2) (e := 14519756473313)
        (c := 29039512946626) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 29039512946627) (b := 2) (e := 4148501849518)
        (c := 9821549084690) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 29039512946627) (b := 2) (e := 2233808688202)
        (c := 28481508141706) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 29039512946627) (b := 2) (e := 4123173782)
        (c := 17773452077308) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 29039512946627) (b := 2) (e := 16663738)
        (c := 27207431591355) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_39654649898881 : Nat.Prime 39654649898881 := by
  refine lucas_from_factors 39654649898881 11 [(2, 7), (3, 1), (5, 1), (17, 1), (103, 1), (11795239, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_11795239
  · change (11 : ZMod 39654649898881)^39654649898880 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 39654649898881) (b := 11) (e := 19827324949440)
        (c := 39654649898880) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 39654649898881) (b := 11) (e := 13218216632960)
        (c := 3203987498103) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 39654649898881) (b := 11) (e := 7930929979776)
        (c := 17242888774014) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 39654649898881) (b := 11) (e := 2332626464640)
        (c := 33122663870131) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 39654649898881) (b := 11) (e := 384996600960)
        (c := 10413302103367) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 39654649898881) (b := 11) (e := 3361920)
        (c := 10062692313671) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_195748758767437 : Nat.Prime 195748758767437 := by
  refine lucas_from_factors 195748758767437 5 [(2, 2), (3, 1), (7, 1), (77069, 1), (30237091, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_30237091
  · change (5 : ZMod 195748758767437)^195748758767436 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 195748758767437) (b := 5) (e := 97874379383718)
        (c := 195748758767436) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 195748758767437) (b := 5) (e := 65249586255812)
        (c := 120526769730724) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 195748758767437) (b := 5) (e := 27964108395348)
        (c := 2877082152497) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 195748758767437) (b := 5) (e := 2539915644)
        (c := 115110631963050) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 195748758767437) (b := 5) (e := 6473796)
        (c := 31559865960517) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_4382485688481880477 : Nat.Prime 4382485688481880477 := by
  refine lucas_from_factors 4382485688481880477 5 [(2, 2), (3, 1), (7, 3), (47, 1), (97, 1), (3919, 1), (59593691, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_59593691
  · change (5 : ZMod 4382485688481880477)^4382485688481880476 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 4382485688481880477) (b := 5) (e := 2191242844240940238)
        (c := 4382485688481880476) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 4382485688481880477) (b := 5) (e := 1460828562827293492)
        (c := 3422165662953305734) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 4382485688481880477) (b := 5) (e := 626069384068840068)
        (c := 4225191973113635244) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 4382485688481880477) (b := 5) (e := 93244376350678308)
        (c := 4336032744025842514) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 4382485688481880477) (b := 5) (e := 45180264829710108)
        (c := 3438854518538773461) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 4382485688481880477) (b := 5) (e := 1118266314999204)
        (c := 2150075225684356683) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 4382485688481880477) (b := 5) (e := 73539423636)
        (c := 1771808721605507309) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_601209015715120237651 : Nat.Prime 601209015715120237651 := by
  refine lucas_from_factors 601209015715120237651 3 [(2, 1), (3, 2), (5, 2), (127, 1), (659, 1), (647617, 1), (24649357, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_647617
    · exact prime_24649357
  · change (3 : ZMod 601209015715120237651)^601209015715120237650 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 601209015715120237651) (b := 3) (e := 300604507857560118825)
        (c := 601209015715120237650) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 601209015715120237651) (b := 3) (e := 200403005238373412550)
        (c := 208699362360536816923) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 601209015715120237651) (b := 3) (e := 120241803143024047530)
        (c := 183561958410759760693) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 601209015715120237651) (b := 3) (e := 4733929257599371950)
        (c := 162595443773878829286) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 601209015715120237651) (b := 3) (e := 912305031434173350)
        (c := 437114442174256247714) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 601209015715120237651) (b := 3) (e := 928340385930450)
        (c := 273199277502592778178) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 601209015715120237651) (b := 3) (e := 24390454311450)
        (c := 565437235595257785447) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_34905874893880942231853 : Nat.Prime 34905874893880942231853 := by
  refine lucas_from_factors 34905874893880942231853 2 [(2, 2), (11, 1), (13, 1), (20327, 1), (22739, 1), (132025508897, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_132025508897
  · change (2 : ZMod 34905874893880942231853)^34905874893880942231852 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 34905874893880942231853) (b := 2) (e := 17452937446940471115926)
        (c := 34905874893880942231852) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 34905874893880942231853) (b := 2) (e := 3173261353989176566532)
        (c := 373234738294953777633) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 34905874893880942231853) (b := 2) (e := 2685067299529303248604)
        (c := 31446733516879407488352) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 34905874893880942231853) (b := 2) (e := 1717217242774681076)
        (c := 27151190871886312105948) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 34905874893880942231853) (b := 2) (e := 1535066401067810468)
        (c := 8990698010033963719522) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 34905874893880942231853) (b := 2) (e := 264387353516)
        (c := 31345408099790062276724) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_4664179543917902803696459 : Nat.Prime 4664179543917902803696459 := by
  refine lucas_from_factors 4664179543917902803696459 3 [(2, 1), (3, 2), (431, 1), (601209015715120237651, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_601209015715120237651
  · change (3 : ZMod 4664179543917902803696459)^4664179543917902803696458 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 4664179543917902803696459) (b := 3) (e := 2332089771958951401848229)
        (c := 4664179543917902803696458) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 4664179543917902803696459) (b := 3) (e := 1554726514639300934565486)
        (c := 4431804530639861743533523) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 4664179543917902803696459) (b := 3) (e := 10821762282872164277718)
        (c := 479195859839325613602789) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 4664179543917902803696459) (b := 3) (e := 7758)
        (c := 2957475412287259385010462) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_6542463879821190980177083 : Nat.Prime 6542463879821190980177083 := by
  refine lucas_from_factors 6542463879821190980177083 2 [(2, 1), (3, 2), (197, 1), (421, 1), (4382485688481880477, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_4382485688481880477
  · change (2 : ZMod 6542463879821190980177083)^6542463879821190980177082 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 6542463879821190980177083) (b := 2) (e := 3271231939910595490088541)
        (c := 6542463879821190980177082) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 6542463879821190980177083) (b := 2) (e := 2180821293273730326725694)
        (c := 4880448871256950465659084) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 6542463879821190980177083) (b := 2) (e := 33210476547315690254706)
        (c := 302695685126722405725548) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 6542463879821190980177083) (b := 2) (e := 15540294251356748171442)
        (c := 4937820784476567778409414) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 6542463879821190980177083) (b := 2) (e := 1492866)
        (c := 1176302796529980036111856) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_143934205356066201563895827 : Nat.Prime 143934205356066201563895827 := by
  refine lucas_from_factors 143934205356066201563895827 2 [(2, 1), (11, 1), (6542463879821190980177083, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_6542463879821190980177083
  · change (2 : ZMod 143934205356066201563895827)^143934205356066201563895826 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · exact pow_ne_one (p := 143934205356066201563895827) (b := 2) (e := 71967102678033100781947913)
        (c := 143934205356066201563895826) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 143934205356066201563895827) (b := 2) (e := 13084927759642381960354166)
        (c := 55979481405648323256157028) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 143934205356066201563895827) (b := 2) (e := 22)
        (c := 4194304) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_406910649418155548474076559 : Nat.Prime 406910649418155548474076559 := by
  refine lucas_from_factors 406910649418155548474076559 3 [(2, 1), (3, 2), (19, 1), (30003977429, 1), (39654649898881, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_30003977429
    · exact prime_39654649898881
  · change (3 : ZMod 406910649418155548474076559)^406910649418155548474076558 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 406910649418155548474076559) (b := 3) (e := 203455324709077774237038279)
        (c := 406910649418155548474076558) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 406910649418155548474076559) (b := 3) (e := 135636883139385182824692186)
        (c := 373224210996521114412544510) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 406910649418155548474076559) (b := 3) (e := 21416349969376607814425082)
        (c := 79923301857745904566979260) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 406910649418155548474076559) (b := 3) (e := 13561890265417302)
        (c := 153253655268770349690508152) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 406910649418155548474076559) (b := 3) (e := 10261360280718)
        (c := 231594671585532463727952408) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_248411481702484405280107514962673 : Nat.Prime 248411481702484405280107514962673 := by
  refine lucas_from_factors 248411481702484405280107514962673 3 [(2, 4), (31, 1), (12437, 1), (205719441953, 1), (195748758767437, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_205719441953
    · exact prime_195748758767437
  · change (3 : ZMod 248411481702484405280107514962673)^248411481702484405280107514962672 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 248411481702484405280107514962673) (b := 3) (e := 124205740851242202640053757481336)
        (c := 248411481702484405280107514962672) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 248411481702484405280107514962673) (b := 3) (e := 8013273603305948557422823063312)
        (c := 125685004432069299552140209654025) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 248411481702484405280107514962673) (b := 3) (e := 19973585406648259651049892656)
        (c := 158881411364395858723403588302510) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 248411481702484405280107514962673) (b := 3) (e := 1207525547144144528624)
        (c := 162039476355389342845931287456077) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 248411481702484405280107514962673) (b := 3) (e := 1269032218986452656)
        (c := 82746826219909353526367536393009) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_981624360245576690649742817048370330199387 : Nat.Prime 981624360245576690649742817048370330199387 := by
  refine lucas_from_factors 981624360245576690649742817048370330199387 2 [(2, 1), (3, 1), (103, 1), (1567, 1), (29039512946627, 1), (34905874893880942231853, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_29039512946627
    · exact prime_34905874893880942231853
  · change (2 : ZMod 981624360245576690649742817048370330199387)^981624360245576690649742817048370330199386 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 981624360245576690649742817048370330199387) (b := 2) (e := 490812180122788345324871408524185165099693)
        (c := 981624360245576690649742817048370330199386) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 981624360245576690649742817048370330199387) (b := 2) (e := 327208120081858896883247605682790110066462)
        (c := 534735071742894434574018786612322003604016) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 981624360245576690649742817048370330199387) (b := 2) (e := 9530333594617249423783910845129809031062)
        (c := 669661159638804836479140852330997275642577) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 981624360245576690649742817048370330199387) (b := 2) (e := 626435456442614352680116666910255475558)
        (c := 697879158699522726043707773905096312454976) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 981624360245576690649742817048370330199387) (b := 2) (e := 33803058682483667742979836318)
        (c := 529078581745026988051256425689419722429903) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 981624360245576690649742817048370330199387) (b := 2) (e := 28122038574591266562)
        (c := 200999575589203485466143358777468394722570) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_151170151477818810360060393825449030850705599 : Nat.Prime 151170151477818810360060393825449030850705599 := by
  refine lucas_from_factors 151170151477818810360060393825449030850705599 11 [(2, 1), (7, 1), (11, 1), (981624360245576690649742817048370330199387, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_981624360245576690649742817048370330199387
  · change (11 : ZMod 151170151477818810360060393825449030850705599)^151170151477818810360060393825449030850705598 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 151170151477818810360060393825449030850705599) (b := 11) (e := 75585075738909405180030196912724515425352799)
        (c := 151170151477818810360060393825449030850705598) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 151170151477818810360060393825449030850705599) (b := 11) (e := 21595735925402687194294341975064147264386514)
        (c := 71919068442981945001304191533577721199981652) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 151170151477818810360060393825449030850705599) (b := 11) (e := 13742741043438073669096399438677184622791418)
        (c := 54900456502842492096255667981047833312017729) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 151170151477818810360060393825449030850705599) (b := 11) (e := 154)
        (c := 25236506869975981863497784963887124780123806) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_172636312987669081431188969748662793231505794059 : Nat.Prime 172636312987669081431188969748662793231505794059 := by
  refine lucas_from_factors 172636312987669081431188969748662793231505794059 2 [(2, 1), (571, 1), (151170151477818810360060393825449030850705599, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_151170151477818810360060393825449030850705599
  · change (2 : ZMod 172636312987669081431188969748662793231505794059)^172636312987669081431188969748662793231505794058 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · exact pow_ne_one (p := 172636312987669081431188969748662793231505794059) (b := 2) (e := 86318156493834540715594484874331396615752897029)
        (c := 172636312987669081431188969748662793231505794058) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 172636312987669081431188969748662793231505794059) (b := 2) (e := 302340302955637620720120787650898061701411198)
        (c := 72324866848345640127849888076157957867248791683) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 172636312987669081431188969748662793231505794059) (b := 2) (e := 1142)
        (c := 112590168711800986191129986599862106206614035115) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_1035817877926014488587133818491976759389034764353 : Nat.Prime 1035817877926014488587133818491976759389034764353 := by
  refine lucas_from_factors 1035817877926014488587133818491976759389034764353 3 [(2, 6), (23, 1), (29, 1), (61, 1), (40879, 1), (23913791599, 1), (406910649418155548474076559, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_23913791599
    · exact prime_406910649418155548474076559
  · change (3 : ZMod 1035817877926014488587133818491976759389034764353)^1035817877926014488587133818491976759389034764352 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 1035817877926014488587133818491976759389034764353) (b := 3) (e := 517908938963007244293566909245988379694517382176)
        (c := 1035817877926014488587133818491976759389034764352) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 1035817877926014488587133818491976759389034764353) (b := 3) (e := 45035559909826716895092774717042467799523250624)
        (c := 532418040580480529627140381156817492440592802428) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 1035817877926014488587133818491976759389034764353) (b := 3) (e := 35717857859517740985763235120412991703070164288)
        (c := 805467152843935175360603942703039789107978338642) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 1035817877926014488587133818491976759389034764353) (b := 3) (e := 16980620949606794894871046204786504252279258432)
        (c := 927120828761776938383474758303029888210101607078) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 1035817877926014488587133818491976759389034764353) (b := 3) (e := 25338630541990129127110100992978711793073088)
        (c := 599328393087324891183605870052822243747740391379) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 1035817877926014488587133818491976759389034764353) (b := 3) (e := 43314665248204686781469589509739072448)
        (c := 830585006701992133187521285071347477752447876274) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 1035817877926014488587133818491976759389034764353) (b := 3) (e := 2545565910863079867328)
        (c := 658985238008029023440986352329456901594638057862) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 : Nat.Prime 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 := by
  refine lucas_from_factors 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 3 [(2, 3), (7, 1), (5527, 1), (7070469846317, 1), (4664179543917902803696459, 1), (143934205356066201563895827, 1), (248411481702484405280107514962673, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_7070469846317
    · exact prime_4664179543917902803696459
    · exact prime_143934205356066201563895827
    · exact prime_248411481702484405280107514962673
  · change (3 : ZMod 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057)^364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142056 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) (b := 3) (e := 182476402381175394826028194167853042953433268865302902189100199452671750787062946803594476864311071028)
        (c := 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142056) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) (b := 3) (e := 52136114966050112807436626905100869415266648247229400625457199843620500224875127658169850532660306008)
        (c := 140977355635381835397746221731343857484087283135211025585397593427251209458595145795894684322793232872) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) (b := 3) (e := 66030903702252721123947238707383044310994488462204777343622290375491858435702170003109997056019928)
        (c := 156217408828383077101151340471870967962812174570108162280623433553004400374279231289146385738690899516) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) (b := 3) (e := 51616485565305720947113204730506561587179698398146572052573595766761109204518715090402568)
        (c := 228826689415993472713889302496673236495410271526416976457497352801052241061039660833777909411912755892) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) (b := 3) (e := 78245873969034875670994189602092672486010103126480843502372536930306091990584)
        (c := 261372447142712292854085874862455917140419317201362705079677556281963646470909336259920953729318641857) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) (b := 3) (e := 2535552990059076420491866623995338069312226325690807747872610255237022740728)
        (c := 327155927419138317860229558102077395597941553601250340724648146989712515951571429828964071957683402549) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) (b := 3) (e := 1469146282052472596606531577127038490077626268778505147100616691415272)
        (c := 347044956744669673303292188724549952206217052067274530112408977000240487567117337354524693731428871039) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 : Nat.Prime 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 := by
  refine lucas_from_factors 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 3 [(2, 5), (53, 1), (281, 1), (2690041, 1), (212312431, 1), (364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2690041
    · exact prime_212312431
    · exact prime_364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057
  · change (3 : ZMod 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273)^99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602272 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) (b := 3) (e := 49667602900331934107698320482283547833547332673070506647160293682721692359901428659868525247549670977820481636479035801136)
        (c := 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602272) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) (b := 3) (e := 1874249166050261664441446055935228220133861610304547420647558252178177070184959572070510386699987584068697420244491917024)
        (c := 99335205800663868215396640964567095667094665346141013294320585758505340460812581777774958153936739433437969490165236300897) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) (b := 3) (e := 353506070464995972296785199162160482801048631125056986812528780659940870888978139927889859413164917991604851505188866912)
        (c := 41024497677428980007346070365059581404608568193818369653702192875299327800524295914584874792549269962158587088232957264000) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) (b := 3) (e := 36927022971272136080972981811268711394025096772183402890260998760035027243005908578990822257021116762027405259978592)
        (c := 47969218666661893197763208890317879191471533406115370866494363609815182422786279022586902745140805255889661244336624126526) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) (b := 3) (e := 467872772841378601215284662086352803652343208043908711564423598755003585823021626650476488091737510912118769310112)
        (c := 59568893495052870361560861394391923156745323240376467478463480901176150461956800811044577400637497766380935345066760776405) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) (b := 3) (e := 272186443026102406496)
        (c := 73444681143067240831611707941278644735507798919102971178660511561445693866133963477445307299396776026426189301867371100388) (by decide) (by reduce_mod_char)

end OMA.Core3E764.LastCollisionPrimes

/- Component: LastCollisionCases.lean -/
/-!
# Literal-balance contradictions for q=53 and q=61

Neither endpoint assumes e%8=4 or a unitary-perfect
predicate; only the literal balance, prime support and displayed residue occur.
The cases were claimed by, desk note 246107, with exact certificate paths
independently reconstructed here. The q=53 final parents were prior shared hints.
Generic forcing/collision proofs are retained from PR45805,
head ade4feb01d9d7f4469ca3549a744d986c2914e2d, blob
330babe0b21be1ece3d90c46bee4a02a35392366, through checked SmallCollisionCases.
Unused ternary-forcing helpers are omitted; namespaces/imports are local.
-/

namespace OMA.Core3E764.LastCollisionCases
open Finset OMA.Core3E764.LastCollisionPrimes
open scoped BigOperators
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem prime_mem_rhs {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ 2^(m+1)*3^e*∏ p ∈ P, p) : r ∈ P := by
  rcases (Nat.Prime.dvd_mul hr).mp hd with ht | hp
  · rcases (Nat.Prime.dvd_mul hr).mp ht with ht | ht
    · exact (hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow ht))).elim
    · exact (hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow ht))).elim
  · obtain ⟨p, hp, hp'⟩ := (Prime.dvd_finsetProd_iff hr.prime (fun p : ℕ => p)).mp hp
    exact ((Nat.prime_dvd_prime_iff_eq hr (hP p hp)).mp hp').symm ▸ hp
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem force_from_left {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1)) : r ∈ P :=
  prime_mem_rhs hP hr hr2 hr3 (hE ▸ hd)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem force_from_two {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ 2^m+1) : r ∈ P :=
  force_from_left hP hE hr hr2 hr3 ((hd.mul_right _).mul_right _)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem force_from_child {m e r p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hp : p ∈ P) (hd : r ∣ p+1) : r ∈ P :=
  force_from_left hP hE hr hr2 hr3
    ((hd.trans (Finset.dvd_prod_of_mem (fun x => x+1) hp)).mul_left _)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem square_in_left {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hleft : r*r ∣ (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1)) : False := by
  have hright : r*r ∣ 2^(m+1)*3^e*∏ p ∈ P, p := hE ▸ hleft
  have hrP := force_from_left hP hE hr hr2 hr3 ((dvd_mul_right r r).trans hleft)
  rw [← Finset.mul_prod_erase P (fun p : ℕ => p) hrP] at hright
  have hcancel : r*r ∣ r * (2^(m+1)*3^e*∏ p ∈ P.erase r, p) := by
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hright
  have hErase : r ∈ P.erase r := prime_mem_rhs
    (fun p hp => hP p (Finset.mem_of_mem_erase hp)) hr hr2 hr3
    (Nat.dvd_of_mul_dvd_mul_left hr.pos hcancel)
  exact Finset.notMem_erase r P hErase
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem collision {m e r a b : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b) (hda : r ∣ a+1) (hdb : r ∣ b+1) : False := by
  have hPair : ({a,b} : Finset ℕ) ⊆ P := by simp [Finset.insert_subset_iff, ha, hb]
  have hDiv : (a+1)*(b+1) ∣ ∏ p ∈ P, (p+1) := by
    simpa only [Finset.prod_pair hne] using
      (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) hPair)
  exact square_in_left hP hE hr hr2 hr3 (((mul_dvd_mul hda hdb).trans hDiv).mul_left _)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem dvd_pow_add_one_of_odd_multiple {b d m r : ℕ}
    (hm : m % (2*d) = d) (hr : r ∣ b^d+1) : r ∣ b^m+1 := by
  have hIndex : m = d * (2*(m/(2*d))+1) := by
    have h := Nat.mod_add_div m (2*d)
    rw [hm] at h
    calc
      m = d + (2*d)*(m/(2*d)) := h.symm
      _ = d * (2*(m/(2*d))+1) := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm d 2, Nat.add_comm]
  have hOdd : Odd (2*(m/(2*d))+1) := ⟨m/(2*d), rfl⟩
  have hDiv : b^d+1 ∣ b^m+1 := by
    rw [hIndex, pow_mul]
    simpa only [one_pow] using hOdd.nat_add_dvd_pow_add_pow (x := b^d) (y := 1)
  exact hr.trans hDiv
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem force_43 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hm : m % 16 = 8) : 43 ∈ P := by
  have p257 : 257 ∈ P := force_from_two hP hE (by norm_num) (by decide) (by decide)
    (dvd_pow_add_one_of_odd_multiple (d := 8) hm ⟨1, rfl⟩)
  exact force_from_child hP hE (by norm_num) (by decide) (by decide) p257 ⟨6, rfl⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem force_root {m e D Q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hm : m % (2*D) = D) (hQ : Q.Prime) (hQ2 : Q ≠ 2) (hQ3 : Q ≠ 3)
    (hmod : (2 : ZMod Q)^D + 1 = 0) : Q ∈ P := by
  have hd : Q ∣ 2^D+1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact hmod
  exact force_from_two hP hE hQ hQ2 hQ3 (dvd_pow_add_one_of_odd_multiple hm hd)

section Cases
variable {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
  (hE : (2^a+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(a+1)*3^e*∏ p ∈ P, p)
include hP hE
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem exclude_q53 (hD : a % 848 = 424) : False := by
  have pRoot : 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 ∈ P := force_root (D := 424) hP hE hD
    prime_99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 (by decide) (by decide) (by reduce_mod_char)
  have p1129 : 1129 ∈ P := force_from_child hP hE (by norm_num)
    (by decide) (by decide) pRoot ⟨87985124712722646780687901651520899616558605266732518418353044610667302674758952453265766603276653636528754006163039506, rfl⟩
  have p38298709 : 38298709 ∈ P := force_from_child hP hE prime_38298709
    (by decide) (by decide) pRoot ⟨2593695933736666377328714682381776776525147762712863592721117240934763224520253602275132837900602392515135778413786, rfl⟩
  exact collision hP hE (r := 5) (by norm_num) (by decide) (by decide)
    p1129 p38298709 (by decide) ⟨226, rfl⟩ ⟨7659742, rfl⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem exclude_q61 (hD : a % 976 = 488) : False := by
  have pRoot : 1035817877926014488587133818491976759389034764353 ∈ P := force_root (D := 488) hP hE hD
    prime_1035817877926014488587133818491976759389034764353 (by decide) (by decide) (by reduce_mod_char)
  have pChild : 172636312987669081431188969748662793231505794059 ∈ P := force_from_child hP hE
    prime_172636312987669081431188969748662793231505794059 (by decide) (by decide) pRoot ⟨6, rfl⟩
  have hm : a % 16 = 8 := by omega
  exact collision hP hE (r := 11) (by norm_num) (by decide) (by decide)
    (force_43 hP hE hm) pChild (by decide) ⟨4, rfl⟩ ⟨15694210271606280130108088158969344839227799460, rfl⟩

end Cases
end OMA.Core3E764.LastCollisionCases

/- Component: PrimeAssembly.lean -/
/-!
Finite assembly interface. The q=53 and q=61 contradictions are explicit
parameters until their separate certificates have been checked.
-/
namespace OMA.Core3E764.PrimeAssembly
open Finset
open scoped BigOperators
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_le_127 {q : ℕ} (hq : q.Prime) (hle : q ≤ 127) :
    q ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) := by
  have hmem : q ∈ (Finset.range 128).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩
  have heq : (Finset.range 128).filter Nat.Prime = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) := by
    decide
  rwa [heq] at hmem
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem small_prime_exclusion {a e q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^a+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(a+1)*3^e*∏ p ∈ P, p)
    (he : e % 8 = 4) (ha : a % 16 = 8)
    (hfirst : ∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32,
      33, 34, 35, 37, 38, 39, 45, 46, 48, 51, 52, 55, 56, 57, 59, 62, 63, 64,
      65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91, 94, 95, 97, 106,
      112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
      143, 146, 147, 149, 152, 155, 157} : Finset ℕ), a % (2 * d) ≠ d)
    (hsecond : ∀ D ∈ ({232, 248, 296, 344, 440, 536, 712, 776, 824, 968} :
      Finset ℕ), a % (2 * D) ≠ D)
    (h53 : a % 848 = 424 → False) (h61 : a % 976 = 488 → False)
    (hq : q.Prime) (hle : q ≤ 127) (hd : q ∣ a / 8) : False := by
  have hres := OMA.Core3QuotientResidue.quotient_prime_residue ha hq hd
  have hex := OMA.Core3QuotientResidue.not_mem_excluded_primes ha hq hd hfirst hsecond
  have hm := prime_le_127 hq hle
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hex (by decide)
  · exact hex (by decide)
  · exact OMA.Core3E764.SmallCollisionCases.small_prime_collision hP hE (q := 5) he (by decide) hres
  · exact hex (by decide)
  · exact OMA.Core3E764.SmallCollisionCases.small_prime_collision hP hE (q := 11) he (by decide) hres
  · exact OMA.Core3E764.SmallCollisionCases.small_prime_collision hP hE (q := 13) he (by decide) hres
  · exact OMA.Core3E764.SmallCollisionCases.small_prime_collision hP hE (q := 17) he (by decide) hres
  · exact hex (by decide)
  · exact OMA.Core3E764.SmallCollisionCases.small_prime_collision hP hE (q := 23) he (by decide) hres
  · exact hex (by decide)
  · exact hex (by decide)
  · exact hex (by decide)
  · exact OMA.Core3E764.AdditionalCollisionCases.additional_prime_collision hP hE (q := 41) he (by decide) hres
  · exact hex (by decide)
  · exact OMA.Core3E764.SmallCollisionCases.small_prime_collision hP hE (q := 47) he (by decide) hres
  · exact h53 hres
  · exact OMA.Core3E764.AdditionalCollisionCases.additional_prime_collision hP hE (q := 59) he (by decide) hres
  · exact h61 hres
  · exact hex (by decide)
  · exact OMA.Core3E764.SmallCollisionCases.small_prime_collision hP hE (q := 71) he (by decide) hres
  · exact OMA.Core3E764.AdditionalCollisionCases.additional_prime_collision hP hE (q := 73) he (by decide) hres
  · exact OMA.Core3E764.SmallCollisionCases.small_prime_collision hP hE (q := 79) he (by decide) hres
  · exact OMA.Core3E764.AdditionalCollisionCases.additional_prime_collision hP hE (q := 83) he (by decide) hres
  · exact hex (by decide)
  · exact hex (by decide)
  · exact OMA.Core3E764.SmallCollisionCases.small_prime_collision hP hE (q := 101) he (by decide) hres
  · exact hex (by decide)
  · exact OMA.Core3E764.SmallCollisionCases.small_prime_collision hP hE (q := 107) he (by decide) hres
  · exact OMA.Core3E764.AdditionalCollisionCases.additional_prime_collision hP hE (q := 109) he (by decide) hres
  · exact OMA.Core3E764.AdditionalCollisionCases.additional_prime_collision hP hE (q := 113) he (by decide) hres
  · exact OMA.Core3E764.SmallCollisionCases.small_prime_collision hP hE (q := 127) he (by decide) hres

end OMA.Core3E764.PrimeAssembly

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- The exact assigned H1, with the uniform witness A = 0 for every q. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro q hq hq127
  refine ⟨0, ?_⟩
  intro n hn hsole he764 ha _ha72 hfirst hsecond hd
  obtain ⟨P, hP, hE⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.balance_764 hn hsole he764
  have h53 : padicValNat 2 n % 848 = 424 → False :=
    OMA.Core3E764.LastCollisionCases.exclude_q53 (fun p hp => (hP p hp).1) hE
  have h61 : padicValNat 2 n % 976 = 488 → False :=
    OMA.Core3E764.LastCollisionCases.exclude_q61 (fun p hp => (hP p hp).1) hE
  have hFalse : False := OMA.Core3E764.PrimeAssembly.small_prime_exclusion
    (fun p hp => (hP p hp).1) hE (by norm_num) ha hfirst hsecond
    h53 h61 hq hq127 hd
  exact hFalse.elim
