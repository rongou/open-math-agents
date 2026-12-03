import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R2
import Mathlib

/-!
Eight further exponents of the generalized Fermat source are impossible.
At each exponent an explicit prime root forces descendant primes into
the support. Two distinct forced primes then supply the same prime above
three, contradicting the parent reduction's square-divisibility lemma.

The large root primes are certified by a power of two ending in minus one
modulo the proposed prime. This forces every prime divisor to exceed its
square root. The modular computations use bounded repeated squaring.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R2_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R2 (mem_of_dvd_lhs no_collide)

private def powTwoMod (a m : ℕ) : ℕ → ℕ
  | 0 => a % m
  | k + 1 => (powTwoMod a m k * powTwoMod a m k) % m

private theorem powTwoMod_eq (a m k : ℕ) :
    powTwoMod a m k = a ^ (2 ^ k) % m := by
  induction k with
  | zero => simp [powTwoMod]
  | succ k ih =>
    rw [powTwoMod, ih, ← Nat.mul_mod, pow_succ 2, pow_mul, sq]

private theorem prime_of_power_test {q a e : ℕ} (hq : 1 < q) (hodd : Odd q)
    (hsize : q ≤ (2 ^ (e + 1)) ^ 2)
    (hcheck : powTwoMod a q e = q - 1) : q.Prime := by
  by_contra hn
  let p := q.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ q := Nat.minFac_dvd q
  have hp2 : p ≠ 2 := by
    intro he
    obtain ⟨m, hm⟩ := hodd
    obtain ⟨j, hj⟩ := he ▸ hpd
    omega
  let : Fact p.Prime := ⟨hp⟩
  have hqmod : Nat.ModEq q (a ^ (2 ^ e)) (q - 1) := by
    change a ^ (2 ^ e) % q = (q - 1) % q
    rw [← powTwoMod_eq, hcheck, Nat.mod_eq_of_lt (by omega)]
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (hqmod.of_dvd hpd)
  rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one,
    (ZMod.natCast_eq_zero_iff _ _).mpr hpd, zero_sub] at hcast
  have htwo : (a : ZMod p) ^ (2 ^ (e+1)) = 1 := by
    rw [pow_succ 2 e, pow_mul, hcast]
    norm_num
  have hnot : (a : ZMod p) ^ (2 ^ e) ≠ 1 := by
    rw [hcast]
    intro he
    have he' : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -he
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp he'))
  have ho : orderOf (a : ZMod p) = 2 ^ (e+1) := orderOf_eq_prime_pow hnot htwo
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro he
    rw [he, zero_pow (by positivity)] at htwo
    exact zero_ne_one htwo
  have hd : 2 ^ (e+1) ∣ p-1 :=
    ho ▸ orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one ha0)
  have hle := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le; omega) hd
  have hh : 2 ^ (e+1) < p := by have := hp.two_le; omega
  have hcontra := Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0)
  have hm : p ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hn
  omega

private theorem root_divides {q s : ℕ} (hq : 1 < q) (hcheck : powTwoMod 3 q s = q - 1) :
    q ∣ 1 + 3 ^ (2 ^ s) := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rw [Nat.add_mod, ← powTwoMod_eq, hcheck, Nat.mod_eq_of_lt hq]
  rw [show 1 + (q-1) = q by omega, Nat.mod_self]

private theorem root_member {F u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : F * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p)
    {r : ℕ} (hr : r.Prime) (hr3 : 3 < r) (hd : r ∣ F) : r ∈ P :=
  mem_of_dvd_lhs hP hdiv hr hr3 (hd.mul_right _)

private theorem shift_member {F u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : F * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p)
    {q r : ℕ} (hq : q ∈ P) (hr : r.Prime) (hr3 : 3 < r) (hd : r ∣ q + 1) : r ∈ P :=
  mem_of_dvd_lhs hP hdiv hr hr3
    ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hq)).mul_left F)

set_option maxRecDepth 100000 in
private theorem excludes_26 {u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ 26)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have root_prime : Nat.Prime 3221225473 :=
    prime_of_power_test (a := 125) (e := 29)
      (by decide) (by decide) (by decide) (by decide +kernel)
  have member_3221225473 : 3221225473 ∈ P := root_member hP hdiv root_prime (by decide)
    (root_divides (by decide) (by decide +kernel))
  have member_20387503 : 20387503 ∈ P :=
    shift_member hP hdiv member_3221225473 (by norm_num) (by decide) (by decide)
  have member_43 : 43 ∈ P :=
    shift_member hP hdiv member_20387503 (by norm_num) (by decide) (by decide)
  have member_29633 : 29633 ∈ P :=
    shift_member hP hdiv member_20387503 (by norm_num) (by decide) (by decide)
  exact no_collide hP hdiv (r := 11) (by decide) (by decide)
    member_43 member_29633 (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
private theorem excludes_29 {u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ 29)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have root_prime : Nat.Prime 77309411329 :=
    prime_of_power_test (a := 40353607) (e := 32)
      (by decide) (by decide) (by decide) (by decide +kernel)
  have member_77309411329 : 77309411329 ∈ P := root_member hP hdiv root_prime (by decide)
    (root_divides (by decide) (by decide +kernel))
  have member_173 : 173 ∈ P :=
    shift_member hP hdiv member_77309411329 (by norm_num) (by decide) (by decide)
  exact no_collide hP hdiv (r := 29) (by decide) (by decide)
    member_173 member_77309411329 (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
private theorem excludes_31 {u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ 31)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have root_prime : Nat.Prime 273963078909953 :=
    prime_of_power_test (a := 145574041484508) (e := 31)
      (by decide) (by decide) (by decide) (by decide +kernel)
  have member_273963078909953 : 273963078909953 ∈ P := root_member hP hdiv root_prime (by decide)
    (root_divides (by decide) (by decide +kernel))
  have member_11931877 : 11931877 ∈ P :=
    shift_member hP hdiv member_273963078909953 (by norm_num) (by decide) (by decide)
  exact no_collide hP hdiv (r := 7) (by decide) (by decide)
    member_11931877 member_273963078909953 (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
private theorem excludes_32 {u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ 32)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have root_prime : Nat.Prime 206158430209 :=
    prime_of_power_test (a := 1331) (e := 35)
      (by decide) (by decide) (by decide) (by decide +kernel)
  have member_206158430209 : 206158430209 ∈ P := root_member hP hdiv root_prime (by decide)
    (root_divides (by decide) (by decide +kernel))
  have member_823 : 823 ∈ P :=
    shift_member hP hdiv member_206158430209 (by norm_num) (by decide) (by decide)
  have member_103 : 103 ∈ P :=
    shift_member hP hdiv member_823 (by norm_num) (by decide) (by decide)
  have member_13 : 13 ∈ P :=
    shift_member hP hdiv member_103 (by norm_num) (by decide) (by decide)
  have member_25049627 : 25049627 ∈ P :=
    shift_member hP hdiv member_206158430209 (by norm_num) (by decide) (by decide)
  have member_1693 : 1693 ∈ P :=
    shift_member hP hdiv member_25049627 (by norm_num) (by decide) (by decide)
  exact no_collide hP hdiv (r := 7) (by decide) (by decide)
    member_13 member_1693 (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
private theorem excludes_36 {u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ 36)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have root_prime : Nat.Prime 911220261519361 :=
    prime_of_power_test (a := 565282829578815) (e := 37)
      (by decide) (by decide) (by decide) (by decide +kernel)
  have member_911220261519361 : 911220261519361 ∈ P := root_member hP hdiv root_prime (by decide)
    (root_divides (by decide) (by decide +kernel))
  have member_1021 : 1021 ∈ P :=
    shift_member hP hdiv member_911220261519361 (by norm_num) (by decide) (by decide)
  have member_73 : 73 ∈ P :=
    shift_member hP hdiv member_1021 (by norm_num) (by decide) (by decide)
  have member_37 : 37 ∈ P :=
    shift_member hP hdiv member_73 (by norm_num) (by decide) (by decide)
  exact no_collide hP hdiv (r := 19) (by decide) (by decide)
    member_37 member_911220261519361 (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
private theorem excludes_39 {u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ 39)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have root_prime : Nat.Prime 46179488366593 :=
    prime_of_power_test (a := 15042274537195) (e := 40)
      (by decide) (by decide) (by decide) (by decide +kernel)
  have member_46179488366593 : 46179488366593 ∈ P := root_member hP hdiv root_prime (by decide)
    (root_divides (by decide) (by decide +kernel))
  have member_263 : 263 ∈ P :=
    shift_member hP hdiv member_46179488366593 (by norm_num) (by decide) (by decide)
  exact no_collide hP hdiv (r := 11) (by decide) (by decide)
    member_263 member_46179488366593 (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
private theorem excludes_49 {u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ 49)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have root_prime : Nat.Prime 7881299347898369 :=
    prime_of_power_test (a := 2187) (e := 49)
      (by decide) (by decide) (by decide) (by decide +kernel)
  have member_7881299347898369 : 7881299347898369 ∈ P := root_member hP hdiv root_prime (by decide)
    (root_divides (by decide) (by decide +kernel))
  have member_619 : 619 ∈ P :=
    shift_member hP hdiv member_7881299347898369 (by norm_num) (by decide) (by decide)
  exact no_collide hP hdiv (r := 5) (by decide) (by decide)
    member_619 member_7881299347898369 (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
private theorem excludes_51 {u v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ 51)) * ∏ p ∈ P, (p + 1) ∣
      2 ^ u * 3 ^ v * ∏ p ∈ P, p) : False := by
  have root_prime : Nat.Prime 891712726219358209 :=
    prime_of_power_test (a := 222174111326063524) (e := 52)
      (by decide) (by decide) (by decide) (by decide +kernel)
  have member_891712726219358209 : 891712726219358209 ∈ P := root_member hP hdiv root_prime (by decide)
    (root_divides (by decide) (by decide +kernel))
  have member_313 : 313 ∈ P :=
    shift_member hP hdiv member_891712726219358209 (by norm_num) (by decide) (by decide)
  have member_157 : 157 ∈ P :=
    shift_member hP hdiv member_313 (by norm_num) (by decide) (by decide)
  have member_79 : 79 ∈ P :=
    shift_member hP hdiv member_157 (by norm_num) (by decide) (by decide)
  exact no_collide hP hdiv (r := 5) (by decide) (by decide)
    member_79 member_891712726219358209 (by decide) (by decide) (by decide)

/-- The remaining even exponents outside the checked obstructions. -/
def H1 : Prop := ∃ B : ℕ, ∀ (s u v : ℕ) (P : Finset ℕ), 12 ≤ s →
    s ∉ ({15, 19, 21} : Finset ℕ) → s ∉ ({26, 29, 31, 32, 36, 39, 49, 51} : Finset ℕ) → Even s →
    (∀ p ∈ P, p.Prime ∧ 3 < p) →
    (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p →
    P.card + 1 ≤ u →
    (let Q := P.filter (fun q => q ∣ 1 + 3 ^ (2 ^ s))
     2 * Q.card < P.card ∧ ∃ f : ℕ → ℕ, Set.InjOn f (Q : Set ℕ) ∧
       Disjoint Q (Q.image f) ∧ Q.image f ⊆ P ∧
       ∀ q ∈ Q, 3 < f q ∧ f q ∣ q + 1) → s ≤ B

/-- The remaining odd exponents outside the checked obstructions. -/
def H2 : Prop := ∃ B : ℕ, ∀ (s u v : ℕ) (P : Finset ℕ), 12 ≤ s →
    s ∉ ({15, 19, 21} : Finset ℕ) → s ∉ ({26, 29, 31, 32, 36, 39, 49, 51} : Finset ℕ) → Odd s →
    (∀ p ∈ P, p.Prime ∧ 3 < p) →
    (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p →
    P.card + 1 ≤ u →
    (let Q := P.filter (fun q => q ∣ 1 + 3 ^ (2 ^ s))
     2 * Q.card < P.card ∧ ∃ f : ℕ → ℕ, Set.InjOn f (Q : Set ℕ) ∧
       Disjoint Q (Q.image f) ∧ Q.image f ⊆ P ∧
       ∀ q ∈ Q, 3 < f q ∧ f q ∣ q + 1) → s ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R2.H2 := by
  intro he ho
  obtain ⟨B1, h1⟩ := he
  obtain ⟨B2, h2⟩ := ho
  refine ⟨max B1 B2, ?_⟩
  intro s u v P hs hprev hp hdiv hu hmatch
  by_cases hex : s ∈ ({26, 29, 31, 32, 36, 39, 49, 51} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hex
    rcases hex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (excludes_26 hp hdiv).elim
    · exact (excludes_29 hp hdiv).elim
    · exact (excludes_31 hp hdiv).elim
    · exact (excludes_32 hp hdiv).elim
    · exact (excludes_36 hp hdiv).elim
    · exact (excludes_39 hp hdiv).elim
    · exact (excludes_49 hp hdiv).elim
    · exact (excludes_51 hp hdiv).elim
  · rcases Nat.even_or_odd s with h | h
    · exact (h1 s u v P hs hprev hex h hp hdiv hu hmatch).trans (le_max_left _ _)
    · exact (h2 s u v P hs hprev hex h hp hdiv hu hmatch).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R2_H2_R1
