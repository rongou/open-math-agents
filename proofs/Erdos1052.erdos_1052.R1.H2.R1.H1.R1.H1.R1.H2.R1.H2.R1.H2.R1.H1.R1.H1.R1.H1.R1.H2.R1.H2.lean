import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Derived from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1 for descendant step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1: 3 is the only repeated odd prime of the unitary perfect number n, its exponent is 13,
-- and a = padicValNat 2 n is an odd multiple of 424 (a mod 848 = 424).  This case is impossible, so any bound works.

namespace S1E1052L424

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1 hiding H1 H2 H3 main

-- Section 1. Lucas certificates for the 122-digit prime factor of 2^424 + 1.
-- 2^424 + 1 = 257 * 1697 * P122.  The certificate pattern is the one of the theorems prime_<p> in
-- reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean (lucas_primality and reduce_mod_char);
-- the prime factorizations of p - 1 were computed for this file.

theorem cast_ne_one_424 {p r : ℕ} (h1 : 1 < r) (h2 : r < p) : ((r : ℕ) : ZMod p) ≠ 1 := by
  intro h
  have h' : ((r : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by rw [h]; simp
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (lt_trans h1 h2)] at h'
  omega

private theorem branch424 {P g d e c : ℕ} (he : (P - 1) / d = e)
    (hc : (g : ZMod P) ^ e = ((c : ℕ) : ZMod P)) (h1 : 1 < c) (h2 : c < P) :
    (g : ZMod P) ^ ((P - 1) / d) ≠ 1 := by
  rw [he, hc]
  exact cast_ne_one_424 h1 h2

theorem pr424_212312431 : Nat.Prime 212312431 := by
  refine lucas_primality 212312431 (3 : ZMod 212312431) ?_ (fun q hq hd => ?_)
  · rw [show 212312431 - 1 = 212312430 from by norm_num]
    reduce_mod_char
  · have e : 212312431 - 1 = [2 ^ 1, 3 ^ 2, 5 ^ 1, 11 ^ 1, 214457 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 212312431) (g := 3) (d := 2) (e := 106156215) (c := 212312430) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 212312431) (g := 3) (d := 3) (e := 70770810) (c := 46745482) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 212312431) (g := 3) (d := 5) (e := 42462486) (c := 112203156) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 212312431) (g := 3) (d := 11) (e := 19301130) (c := 190459739) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 212312431) (g := 3) (d := 214457) (e := 990) (c := 111031079) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char

theorem pr424_7070469846317 : Nat.Prime 7070469846317 := by
  refine lucas_primality 7070469846317 (2 : ZMod 7070469846317) ?_ (fun q hq hd => ?_)
  · rw [show 7070469846317 - 1 = 7070469846316 from by norm_num]
    reduce_mod_char
  · have e : 7070469846317 - 1 = [2 ^ 2, 85819 ^ 1, 20597041 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 7070469846317) (g := 2) (d := 2) (e := 3535234923158) (c := 7070469846316) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 7070469846317) (g := 2) (d := 85819) (e := 82388164) (c := 2028086298341) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 7070469846317) (g := 2) (d := 20597041) (e := 343276) (c := 1261231781738) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char

theorem pr424_601209015715120237651 : Nat.Prime 601209015715120237651 := by
  refine lucas_primality 601209015715120237651 (3 : ZMod 601209015715120237651) ?_ (fun q hq hd => ?_)
  · rw [show 601209015715120237651 - 1 = 601209015715120237650 from by norm_num]
    reduce_mod_char
  · have e : 601209015715120237651 - 1 = [2 ^ 1, 3 ^ 2, 5 ^ 2, 127 ^ 1, 659 ^ 1, 647617 ^ 1, 24649357 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 601209015715120237651) (g := 3) (d := 2) (e := 300604507857560118825) (c := 601209015715120237650) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 601209015715120237651) (g := 3) (d := 3) (e := 200403005238373412550) (c := 208699362360536816923) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 601209015715120237651) (g := 3) (d := 5) (e := 120241803143024047530) (c := 183561958410759760693) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 601209015715120237651) (g := 3) (d := 127) (e := 4733929257599371950) (c := 162595443773878829286) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 601209015715120237651) (g := 3) (d := 659) (e := 912305031434173350) (c := 437114442174256247714) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 601209015715120237651) (g := 3) (d := 647617) (e := 928340385930450) (c := 273199277502592778178) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 601209015715120237651) (g := 3) (d := 24649357) (e := 24390454311450) (c := 565437235595257785447) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char

theorem pr424_4664179543917902803696459 : Nat.Prime 4664179543917902803696459 := by
  refine lucas_primality 4664179543917902803696459 (3 : ZMod 4664179543917902803696459) ?_ (fun q hq hd => ?_)
  · rw [show 4664179543917902803696459 - 1 = 4664179543917902803696458 from by norm_num]
    reduce_mod_char
  · have e : 4664179543917902803696459 - 1 = [2 ^ 1, 3 ^ 2, 431 ^ 1, 601209015715120237651 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 4664179543917902803696459) (g := 3) (d := 2) (e := 2332089771958951401848229) (c := 4664179543917902803696458) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 4664179543917902803696459) (g := 3) (d := 3) (e := 1554726514639300934565486) (c := 4431804530639861743533523) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 4664179543917902803696459) (g := 3) (d := 431) (e := 10821762282872164277718) (c := 479195859839325613602789) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr424_601209015715120237651).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 4664179543917902803696459) (g := 3) (d := 601209015715120237651) (e := 7758) (c := 2957475412287259385010462) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char

theorem pr424_59593691 : Nat.Prime 59593691 := by
  refine lucas_primality 59593691 (2 : ZMod 59593691) ?_ (fun q hq hd => ?_)
  · rw [show 59593691 - 1 = 59593690 from by norm_num]
    reduce_mod_char
  · have e : 59593691 - 1 = [2 ^ 1, 5 ^ 1, 13 ^ 1, 19 ^ 1, 23 ^ 1, 1049 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 59593691) (g := 2) (d := 2) (e := 29796845) (c := 59593690) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 59593691) (g := 2) (d := 5) (e := 11918738) (c := 49171830) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 59593691) (g := 2) (d := 13) (e := 4584130) (c := 25248814) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 59593691) (g := 2) (d := 19) (e := 3136510) (c := 28356725) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 59593691) (g := 2) (d := 23) (e := 2591030) (c := 48240040) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 59593691) (g := 2) (d := 1049) (e := 56810) (c := 39607565) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char

theorem pr424_4382485688481880477 : Nat.Prime 4382485688481880477 := by
  refine lucas_primality 4382485688481880477 (5 : ZMod 4382485688481880477) ?_ (fun q hq hd => ?_)
  · rw [show 4382485688481880477 - 1 = 4382485688481880476 from by norm_num]
    reduce_mod_char
  · have e : 4382485688481880477 - 1 = [2 ^ 2, 3 ^ 1, 7 ^ 3, 47 ^ 1, 97 ^ 1, 3919 ^ 1, 59593691 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 4382485688481880477) (g := 5) (d := 2) (e := 2191242844240940238) (c := 4382485688481880476) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 4382485688481880477) (g := 5) (d := 3) (e := 1460828562827293492) (c := 3422165662953305734) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 4382485688481880477) (g := 5) (d := 7) (e := 626069384068840068) (c := 4225191973113635244) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 4382485688481880477) (g := 5) (d := 47) (e := 93244376350678308) (c := 4336032744025842514) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 4382485688481880477) (g := 5) (d := 97) (e := 45180264829710108) (c := 3438854518538773461) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 4382485688481880477) (g := 5) (d := 3919) (e := 1118266314999204) (c := 2150075225684356683) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr424_59593691).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 4382485688481880477) (g := 5) (d := 59593691) (e := 73539423636) (c := 1771808721605507309) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char

theorem pr424_6542463879821190980177083 : Nat.Prime 6542463879821190980177083 := by
  refine lucas_primality 6542463879821190980177083 (2 : ZMod 6542463879821190980177083) ?_ (fun q hq hd => ?_)
  · rw [show 6542463879821190980177083 - 1 = 6542463879821190980177082 from by norm_num]
    reduce_mod_char
  · have e : 6542463879821190980177083 - 1 = [2 ^ 1, 3 ^ 2, 197 ^ 1, 421 ^ 1, 4382485688481880477 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 6542463879821190980177083) (g := 2) (d := 2) (e := 3271231939910595490088541) (c := 6542463879821190980177082) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 6542463879821190980177083) (g := 2) (d := 3) (e := 2180821293273730326725694) (c := 4880448871256950465659084) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 6542463879821190980177083) (g := 2) (d := 197) (e := 33210476547315690254706) (c := 302695685126722405725548) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 6542463879821190980177083) (g := 2) (d := 421) (e := 15540294251356748171442) (c := 4937820784476567778409414) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr424_4382485688481880477).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 6542463879821190980177083) (g := 2) (d := 4382485688481880477) (e := 1492866) (c := 1176302796529980036111856) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char

theorem pr424_143934205356066201563895827 : Nat.Prime 143934205356066201563895827 := by
  refine lucas_primality 143934205356066201563895827 (2 : ZMod 143934205356066201563895827) ?_ (fun q hq hd => ?_)
  · rw [show 143934205356066201563895827 - 1 = 143934205356066201563895826 from by norm_num]
    reduce_mod_char
  · have e : 143934205356066201563895827 - 1 = [2 ^ 1, 11 ^ 1, 6542463879821190980177083 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 143934205356066201563895827) (g := 2) (d := 2) (e := 71967102678033100781947913) (c := 143934205356066201563895826) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 143934205356066201563895827) (g := 2) (d := 11) (e := 13084927759642381960354166) (c := 55979481405648323256157028) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr424_6542463879821190980177083).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 143934205356066201563895827) (g := 2) (d := 6542463879821190980177083) (e := 22) (c := 4194304) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char

theorem pr424_205719441953 : Nat.Prime 205719441953 := by
  refine lucas_primality 205719441953 (3 : ZMod 205719441953) ?_ (fun q hq hd => ?_)
  · rw [show 205719441953 - 1 = 205719441952 from by norm_num]
    reduce_mod_char
  · have e : 205719441953 - 1 = [2 ^ 5, 2711 ^ 1, 2371351 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 205719441953) (g := 3) (d := 2) (e := 102859720976) (c := 205719441952) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 205719441953) (g := 3) (d := 2711) (e := 75883232) (c := 4273560570) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 205719441953) (g := 3) (d := 2371351) (e := 86752) (c := 10834566385) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char

theorem pr424_195748758767437 : Nat.Prime 195748758767437 := by
  refine lucas_primality 195748758767437 (5 : ZMod 195748758767437) ?_ (fun q hq hd => ?_)
  · rw [show 195748758767437 - 1 = 195748758767436 from by norm_num]
    reduce_mod_char
  · have e : 195748758767437 - 1 = [2 ^ 2, 3 ^ 1, 7 ^ 1, 77069 ^ 1, 30237091 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 195748758767437) (g := 5) (d := 2) (e := 97874379383718) (c := 195748758767436) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 195748758767437) (g := 5) (d := 3) (e := 65249586255812) (c := 120526769730724) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 195748758767437) (g := 5) (d := 7) (e := 27964108395348) (c := 2877082152497) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 195748758767437) (g := 5) (d := 77069) (e := 2539915644) (c := 115110631963050) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 195748758767437) (g := 5) (d := 30237091) (e := 6473796) (c := 31559865960517) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char

theorem pr424_248411481702484405280107514962673 : Nat.Prime 248411481702484405280107514962673 := by
  refine lucas_primality 248411481702484405280107514962673 (3 : ZMod 248411481702484405280107514962673) ?_ (fun q hq hd => ?_)
  · rw [show 248411481702484405280107514962673 - 1 = 248411481702484405280107514962672 from by norm_num]
    reduce_mod_char
  · have e : 248411481702484405280107514962673 - 1 = [2 ^ 4, 31 ^ 1, 12437 ^ 1, 205719441953 ^ 1, 195748758767437 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 248411481702484405280107514962673) (g := 3) (d := 2) (e := 124205740851242202640053757481336) (c := 248411481702484405280107514962672) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 248411481702484405280107514962673) (g := 3) (d := 31) (e := 8013273603305948557422823063312) (c := 125685004432069299552140209654025) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 248411481702484405280107514962673) (g := 3) (d := 12437) (e := 19973585406648259651049892656) (c := 158881411364395858723403588302510) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr424_205719441953).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 248411481702484405280107514962673) (g := 3) (d := 205719441953) (e := 1207525547144144528624) (c := 162039476355389342845931287456077) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr424_195748758767437).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 248411481702484405280107514962673) (g := 3) (d := 195748758767437) (e := 1269032218986452656) (c := 82746826219909353526367536393009) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char

theorem pr424_364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 : Nat.Prime 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 := by
  refine lucas_primality 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 (3 : ZMod 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) ?_ (fun q hq hd => ?_)
  · rw [show 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 - 1 = 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142056 from by norm_num]
    reduce_mod_char
  · have e : 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 - 1 = [2 ^ 3, 7 ^ 1, 5527 ^ 1, 7070469846317 ^ 1, 4664179543917902803696459 ^ 1, 143934205356066201563895827 ^ 1, 248411481702484405280107514962673 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) (g := 3) (d := 2) (e := 182476402381175394826028194167853042953433268865302902189100199452671750787062946803594476864311071028) (c := 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142056) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) (g := 3) (d := 7) (e := 52136114966050112807436626905100869415266648247229400625457199843620500224875127658169850532660306008) (c := 140977355635381835397746221731343857484087283135211025585397593427251209458595145795894684322793232872) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) (g := 3) (d := 5527) (e := 66030903702252721123947238707383044310994488462204777343622290375491858435702170003109997056019928) (c := 156217408828383077101151340471870967962812174570108162280623433553004400374279231289146385738690899516) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr424_7070469846317).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) (g := 3) (d := 7070469846317) (e := 51616485565305720947113204730506561587179698398146572052573595766761109204518715090402568) (c := 228826689415993472713889302496673236495410271526416976457497352801052241061039660833777909411912755892) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr424_4664179543917902803696459).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) (g := 3) (d := 4664179543917902803696459) (e := 78245873969034875670994189602092672486010103126480843502372536930306091990584) (c := 261372447142712292854085874862455917140419317201362705079677556281963646470909336259920953729318641857) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr424_143934205356066201563895827).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) (g := 3) (d := 143934205356066201563895827) (e := 2535552990059076420491866623995338069312226325690807747872610255237022740728) (c := 327155927419138317860229558102077395597941553601250340724648146989712515951571429828964071957683402549) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr424_248411481702484405280107514962673).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) (g := 3) (d := 248411481702484405280107514962673) (e := 1469146282052472596606531577127038490077626268778505147100616691415272) (c := 347044956744669673303292188724549952206217052067274530112408977000240487567117337354524693731428871039) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char

theorem pr424_99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 : Nat.Prime 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 := by
  refine lucas_primality 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 (3 : ZMod 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) ?_ (fun q hq hd => ?_)
  · rw [show 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 - 1 = 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602272 from by norm_num]
    reduce_mod_char
  · have e : 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 - 1 = [2 ^ 5, 53 ^ 1, 281 ^ 1, 2690041 ^ 1, 212312431 ^ 1, 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) (g := 3) (d := 2) (e := 49667602900331934107698320482283547833547332673070506647160293682721692359901428659868525247549670977820481636479035801136) (c := 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602272) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) (g := 3) (d := 53) (e := 1874249166050261664441446055935228220133861610304547420647558252178177070184959572070510386699987584068697420244491917024) (c := 99335205800663868215396640964567095667094665346141013294320585758505340460812581777774958153936739433437969490165236300897) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) (g := 3) (d := 281) (e := 353506070464995972296785199162160482801048631125056986812528780659940870888978139927889859413164917991604851505188866912) (c := 41024497677428980007346070365059581404608568193818369653702192875299327800524295914584874792549269962158587088232957264000) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) (g := 3) (d := 2690041) (e := 36927022971272136080972981811268711394025096772183402890260998760035027243005908578990822257021116762027405259978592) (c := 47969218666661893197763208890317879191471533406115370866494363609815182422786279022586902745140805255889661244336624126526) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr424_212312431).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) (g := 3) (d := 212312431) (e := 467872772841378601215284662086352803652343208043908711564423598755003585823021626650476488091737510912118769310112) (c := 59568893495052870361560861394391923156745323240376467478463480901176150461956800811044577400637497766380935345066760776405) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq pr424_364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      refine branch424 (P := 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273) (g := 3) (d := 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057) (e := 272186443026102406496) (c := 73444681143067240831611707941278644735507798919102971178660511561445693866133963477445307299396776026426189301867371100388) (by norm_num) ?_ (by norm_num) (by norm_num)
      push_cast
      reduce_mod_char

-- Section 2. The class a = 424 mod 848 is impossible.
-- If a is an odd multiple of 424 then 2^424 + 1 divides 2^a + 1, so its prime factor P122 is a simple prime
-- of n; 1129 divides P122 + 1, so 1129 is a simple prime of n; and 5 divides both 1129 + 1 and 19 + 1, where
-- 19 is forced by 3^13 + 1 = 4 * 398581 and 398581 + 1 = 2 * 17 * 19 * 617.  The prime 5 has two sources.
theorem not_odd_mul_424 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 13) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 13 * ∏ p ∈ P, p) :
    m % (2 * 424) ≠ 424 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro h
  have hd := two_pow_add_one_dvd_of_odd_mul (d := 424) h
  have g398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581 (by norm_num)
  have e424 : (2 : ℕ) ^ 424 = 2 ^ 212 * 2 ^ 212 := by rw [← pow_add]
  rw [e424] at hd
  have qbig : 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 ∣ 2 ^ 212 * 2 ^ 212 + 1 := ⟨436129, by norm_num⟩
  have gbig : 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 ∈ P := S2 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 pr424_99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 (by norm_num) (hnz (by norm_num)) (qbig.trans hd)
  have g1129 : 1129 ∈ P := S1 1129 (by norm_num) (by norm_num) (hnz (by norm_num)) 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 gbig (by norm_num)
  exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 1129 g1129 (by norm_num) (by norm_num)) (by norm_num)

-- Section 3. From a unitary perfect number to the balance equation (as in the main theorems of the parent files).
theorem no_upn_424 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 = 13)
    (hc : padicValNat 2 n % 848 = 424) : False := by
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
  rw [he] at E
  have t1 := not_odd_mul_424 hP E
  rw [ha] at t1
  exact t1 hc

end S1E1052L424


set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n h hiff he _ _ _ _ _ _ _ _ hc
  exact (S1E1052L424.no_upn_424 h hiff he hc).elim
