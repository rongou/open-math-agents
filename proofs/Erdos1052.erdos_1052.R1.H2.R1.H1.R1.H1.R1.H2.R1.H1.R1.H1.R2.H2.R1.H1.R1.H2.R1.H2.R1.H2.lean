import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
For `k = 2` every solution contains the prime 5.

Suppose `5 ∉ T`. Some prime factor `q0 > 800` of `2 ^ p + 1` with `3 ∣ q0 + 1` is a member
(`root_carrier`). The 3-adic budget is `2 * 2 - 1 = 3` (`three_budget`) and `q0` uses one unit,
so every set of members without `q0` has at most 2 units. Hence 53 and 107 are not members, and
the members up to 127 lie in a set of eight primes (`small_members2`).
The leaf bound (`leaf_product_bound2`) bounds the weight `∏ (r + 1) / r` over `T` by the product
of three terms: the exact weights of the members up to 127, each times a penalty `pen2 S c ≥ 1`
that covers a possible parent `l > 127` of `c` with `3 ∤ l + 1` (the `ncparent` lemmas);
the factors `(l + 1) / (l - 1)` of the leaves `l > 127` with `3 ∣ l + 1`, which are at most
`804 / 802` for `q0` and `132 / 130` for each other one; and `2048 / 2047` for all Mersenne
leaves together. The numeric bound (`final_num2`) then contradicts the weight identity
(`weight_eq`).
-/

open Finset

namespace OMA.K2

/-- A prime other than 2 and 3 that divides `2 ^ n * 9 ^ k * ∏ T` is a member of `T`. -/
lemma q1_mem_of_prime_dvd {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime ∧ 3 < r) {n k d : ℕ}
    (hd : d.Prime) (hd2 : d ≠ 2) (hd3 : d ≠ 3) (h : d ∣ 2 ^ n * 9 ^ k * ∏ r ∈ T, r) :
    d ∈ T := by
  rcases hd.dvd_mul.mp h with h1 | h1
  · rcases hd.dvd_mul.mp h1 with h2 | h2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp (hd.dvd_of_dvd_pow h2)) hd2
    · have h9 : d ∣ 3 * 3 := hd.dvd_of_dvd_pow h2
      have h3 : d ∣ 3 := by rcases hd.dvd_mul.mp h9 with h | h <;> exact h
      exact absurd ((Nat.prime_dvd_prime_iff_eq hd Nat.prime_three).mp h3) hd3
  · obtain ⟨r, hr, hdr⟩ := (Prime.dvd_finsetProd_iff hd.prime _).mp h1
    rwa [(Nat.prime_dvd_prime_iff_eq hd (hT r hr).1).mp hdr]

/-- The square of a member of `T` does not divide `2 ^ n * 9 ^ k * ∏ T`. -/
lemma q1_no_sq {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime ∧ 3 < r) {n k c : ℕ} (hc : c ∈ T)
    (h : c * c ∣ 2 ^ n * 9 ^ k * ∏ r ∈ T, r) : False := by
  have hcp := (hT c hc).1
  have hc3 := (hT c hc).2
  have hR : ∏ r ∈ T, r = c * ∏ r ∈ T.erase c, r := (mul_prod_erase T (fun r => r) hc).symm
  rw [hR, mul_left_comm] at h
  have h' : c ∣ 2 ^ n * 9 ^ k * ∏ r ∈ T.erase c, r := Nat.dvd_of_mul_dvd_mul_left hcp.pos h
  exact notMem_erase c T
    (q1_mem_of_prime_dvd (fun r hr => hT r (mem_of_mem_erase hr)) hcp (by omega) (by omega) h')

theorem closure {p k : ℕ} {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (E : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, r)) :
    ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T := by
  intro r hr s hs hs3 hsr
  refine q1_mem_of_prime_dvd hT hs (by omega) (by omega) (n := p - 3 * k) (k := k) ?_
  rw [← E]
  exact (hsr.trans (dvd_prod_of_mem (fun r => r + 1) hr)).mul_left _

theorem uniq_parent {p k : ℕ} {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (E : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, r)) :
    ∀ r ∈ T, ∀ a ∈ T, ∀ b ∈ T, r ∣ a + 1 → r ∣ b + 1 → a = b := by
  intro r hr a ha b hb hra hrb
  by_contra hab
  have hsub : ({a, b} : Finset ℕ) ⊆ T := by simp [insert_subset_iff, ha, hb]
  have h := prod_dvd_prod_of_subset _ _ (fun r => r + 1) hsub
  rw [prod_pair hab] at h
  refine q1_no_sq hT hr (n := p - 3 * k) (k := k) ?_
  rw [← E]
  exact ((mul_dvd_mul hra hrb).trans h).mul_left _

theorem weight_eq {p k : ℕ} {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime ∧ 3 < r) (hk : 3 * k ≤ p)
    (E : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, r)) :
    (∏ r ∈ T, ((r : ℚ) + 1) / r) * ((2 : ℚ) ^ p + 1) * 8 ^ k = 9 ^ k * 2 ^ p := by
  have hY : (∏ r ∈ T, (r : ℚ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun r hr => by exact_mod_cast (hT r hr).1.ne_zero
  have EQ : ((2 : ℚ) ^ p + 1) * (∏ r ∈ T, ((r : ℚ) + 1)) =
      2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, (r : ℚ)) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have e2 : (2 : ℚ) ^ p = 2 ^ (p - 3 * k) * 8 ^ k := by
    rw [show (8 : ℚ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_add, Nat.sub_add_cancel hk]
  rw [prod_div_distrib, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hY]
  linear_combination (8 : ℚ) ^ k * EQ - 9 ^ k * (∏ r ∈ T, (r : ℚ)) * e2

theorem three_budget {p k : ℕ} {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime ∧ 3 < r) (hp : Odd p)
    (E : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, r))
    (C : Finset ℕ) (hC : C ⊆ T) (b : ℕ → ℕ) (hb : ∀ c ∈ C, 3 ^ b c ∣ c + 1) :
    (∑ c ∈ C, b c) + 1 ≤ 2 * k := by
  have h3s : 3 ∣ 2 ^ p + 1 := by simpa using hp.nat_add_dvd_pow_add_pow 2 1
  have hC3 : 3 ^ (∑ c ∈ C, b c) ∣ ∏ c ∈ C, (c + 1) := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_dvd_prod_of_dvd _ _ hb
  have hCT : ∏ c ∈ C, (c + 1) ∣ ∏ r ∈ T, (r + 1) :=
    prod_dvd_prod_of_subset _ _ (fun r => r + 1) hC
  have h : 3 ^ ((∑ c ∈ C, b c) + 1) ∣ 2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, r) := by
    rw [← E, pow_succ']
    exact mul_dvd_mul h3s (hC3.trans hCT)
  have hcopP : Nat.Coprime (3 ^ ((∑ c ∈ C, b c) + 1)) (∏ r ∈ T, r) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes Nat.prime_three (hT r hr).1).mpr (by have := (hT r hr).2; omega))
  have hcop2 : Nat.Coprime (3 ^ ((∑ c ∈ C, b c) + 1)) (2 ^ (p - 3 * k)) :=
    Nat.Coprime.pow _ _ (by norm_num)
  have h9 : 3 ^ ((∑ c ∈ C, b c) + 1) ∣ 3 ^ (2 * k) := by
    have := hcop2.dvd_of_dvd_mul_left (hcopP.dvd_of_dvd_mul_right h)
    rwa [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul] at this
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h9

/-- A number that is 2 mod 3 has a prime factor that is 2 mod 3. -/
lemma q1_exists_prime_two_mod_three (n : ℕ) (hn : n % 3 = 2) :
    ∃ q, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hpr : n.Prime
    · exact ⟨n, hpr, dvd_rfl, hn⟩
    · -- `n = a * b` with `2 ≤ a < n`; one of the two factors is 2 mod 3
      obtain ⟨a, ⟨b, rfl⟩, ha2, halt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hpr
      have hblt : b < a * b := by
        have hb0 : 0 < b := Nat.pos_of_ne_zero fun h => by simp [h] at hn
        nlinarith
      rw [Nat.mul_mod] at hn
      have ha3 : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      rcases ha3 with h | h | h
      · rw [h] at hn
        omega
      · rw [h] at hn
        obtain ⟨q, hq, hqb, hq3⟩ := ih b hblt (by omega)
        exact ⟨q, hq, hqb.mul_left a, hq3⟩
      · obtain ⟨q, hq, hqa, hq3⟩ := ih a halt h
        exact ⟨q, hq, hqa.mul_right b, hq3⟩

/-- `2 ^ p` is 5 mod 9 when `p` is 5 mod 6, because `2 ^ 6` is 1 mod 9. -/
lemma q1_two_pow_mod_nine {p : ℕ} (hp : p % 6 = 5) : 2 ^ p % 9 = 5 := by
  have h64 : 2 ^ 6 ≡ 1 [MOD 9] := by decide
  have h := (h64.pow (p / 6)).mul_right (2 ^ 5)
  rw [← pow_mul, ← pow_add, show 6 * (p / 6) + 5 = p by omega, one_pow] at h
  exact h

/-- For primes `p`, `q` with `q ≠ 2`, `q ≠ 3` and `q ∣ 2 ^ p + 1`, the order of 2 modulo `q`
is `2 * p`, so `2 * p ∣ q - 1`. -/
lemma q1_two_mul_dvd_pred {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hd : q ∣ 2 ^ p + 1) : 2 * p ∣ q - 1 := by
  have := Fact.mk hq
  have hneg : (2 : ZMod q) ^ p = -1 :=
    eq_neg_of_add_eq_zero_left
      (by exact_mod_cast (ZMod.natCast_eq_zero_iff (2 ^ p + 1) q).mpr hd)
  have h2 : (2 : ZMod q) ≠ 0 := fun h => hq2 <|
    (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h))
  have hord : orderOf (2 : ZMod q) = 2 * p := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by have := hp.pos; omega) ?_ ?_
    · rw [mul_comm, pow_mul, hneg]
      norm_num
    · intro r hr hr2p h1
      rcases hr.dvd_mul.mp hr2p with h | h
      · -- `r = 2`: then `2 ^ p = 1`, so `-1 = 1` and `2 = 0` in `ZMod q`
        obtain rfl := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h
        rw [Nat.mul_div_cancel_left _ (by norm_num), hneg] at h1
        exact h2 (by linear_combination -h1)
      · -- `r = p`: then `2 ^ 2 = 1`, so `3 = 0` in `ZMod q`
        obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hp).mp h
        rw [Nat.mul_div_cancel _ hr.pos] at h1
        refine hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
          ((ZMod.natCast_eq_zero_iff 3 q).mp ?_))
        push_cast
        linear_combination h1
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one h2

theorem root_carrier {p k : ℕ} {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (hp : p.Prime) (hp400 : 400 < p) (hp3 : p % 3 = 2)
    (E : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, r)) :
    ∃ q ∈ T, 800 < q ∧ 3 ∣ q + 1 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h9 := q1_two_pow_mod_nine (p := p) (by omega)
  -- `2 ^ p + 1 = 3 * N` with `N % 3 = 2`; take a prime factor `q` of `N` with `q % 3 = 2`
  obtain ⟨q, hq, hqN, hq3⟩ := q1_exists_prime_two_mod_three ((2 ^ p + 1) / 3) (by omega)
  have hqd : q ∣ 2 ^ p + 1 := hqN.trans (Nat.div_dvd_of_dvd (by omega))
  -- `q` is odd: otherwise 2 divides `2 ^ p + 1` and `2 ^ p`, so 2 divides 1
  have hq2 : q ≠ 2 := fun h => by
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right (dvd_pow_self 2 hp.ne_zero)).mp (h ▸ hqd)
    omega
  have hq3' : q ≠ 3 := by omega
  have hqT : q ∈ T := by
    refine q1_mem_of_prime_dvd hT hq hq2 hq3' (n := p - 3 * k) (k := k) ?_
    rw [← E]
    exact hqd.mul_right _
  have hle : 2 * p ≤ q - 1 :=
    Nat.le_of_dvd (by have := hq.two_le; omega) (q1_two_mul_dvd_pred hp hq hq2 hq3' hqd)
  exact ⟨q, hqT, by omega, by omega⟩

set_option maxHeartbeats 1000000 in
theorem small_members2 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T)
    (h5 : 5 ∉ T) (h53 : 53 ∉ T) (h107 : 107 ∉ T) :
    ∀ r ∈ T, r ≤ 127 → r ∈ ({11, 23, 31, 43, 47, 61, 71, 127} : Finset ℕ) := by
  -- primes excluded by hT
  have n7 : 7 ∉ T := fun h => (hT 7 h).2.2 (by simp)
  have n17 : 17 ∉ T := fun h => (hT 17 h).2.2 (by simp)
  have n67 : 67 ∉ T := fun h => (hT 67 h).2.2 (by simp)
  have n83 : 83 ∉ T := fun h => (hT 83 h).2.2 (by simp)
  -- primes excluded by closure: a prime above 3 dividing r + 1 would be a member
  have n13 : 13 ∉ T := fun h => n7 (hcl 13 h 7 (by norm_num) (by norm_num) (by norm_num))
  have n19 : 19 ∉ T := fun h => h5 (hcl 19 h 5 (by norm_num) (by norm_num) (by norm_num))
  have n29 : 29 ∉ T := fun h => h5 (hcl 29 h 5 (by norm_num) (by norm_num) (by norm_num))
  have n37 : 37 ∉ T := fun h => n19 (hcl 37 h 19 (by norm_num) (by norm_num) (by norm_num))
  have n41 : 41 ∉ T := fun h => n7 (hcl 41 h 7 (by norm_num) (by norm_num) (by norm_num))
  have n59 : 59 ∉ T := fun h => h5 (hcl 59 h 5 (by norm_num) (by norm_num) (by norm_num))
  have n73 : 73 ∉ T := fun h => n37 (hcl 73 h 37 (by norm_num) (by norm_num) (by norm_num))
  have n79 : 79 ∉ T := fun h => h5 (hcl 79 h 5 (by norm_num) (by norm_num) (by norm_num))
  have n89 : 89 ∉ T := fun h => h5 (hcl 89 h 5 (by norm_num) (by norm_num) (by norm_num))
  have n97 : 97 ∉ T := fun h => n7 (hcl 97 h 7 (by norm_num) (by norm_num) (by norm_num))
  have n101 : 101 ∉ T := fun h => n17 (hcl 101 h 17 (by norm_num) (by norm_num) (by norm_num))
  have n103 : 103 ∉ T := fun h => n13 (hcl 103 h 13 (by norm_num) (by norm_num) (by norm_num))
  have n109 : 109 ∉ T := fun h => h5 (hcl 109 h 5 (by norm_num) (by norm_num) (by norm_num))
  have n113 : 113 ∉ T := fun h => n19 (hcl 113 h 19 (by norm_num) (by norm_num) (by norm_num))
  intro r hr hle
  have hp := (hT r hr).1
  have h3 := (hT r hr).2.1
  -- 124 cases: excluded prime, or not a prime, or one of the eight listed values
  interval_cases r <;> first | contradiction | (norm_num at hp; done) | simp

-- The eight ncparent lemmas share one pattern: write l + 1 = c * m, assume l is below the
-- bound, and go through the short range of m. Each case ends in one of three ways:
-- 3 ∣ l + 1 (omega), l is not a prime (norm_num), or closure puts 5 or 7 in T.

theorem ncparent (c B : ℕ) (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T)
    (h5 : 5 ∉ T) (n7 : 7 ∉ T)
    (hc : (c = 11 ∧ B = 241) ∨ (c = 23 ∧ B = 367) ∨ (c = 31 ∧ B = 991) ∨
      (c = 43 ∧ B = 601) ∨ (c = 47 ∧ B = 751) ∨ (c = 61 ∧ B = 487) ∨
      (c = 71 ∧ B = 283) ∨ (c = 127 ∧ B = 1269)) :
    ∀ l ∈ T, 127 < l → c ∣ l + 1 → ¬ 3 ∣ l + 1 → B ≤ l := by
  intro l hl h127 hd h3
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = c * m - 1 := by omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    have hm1 : 2 ≤ m := by omega
    have hm2 : m ≤ 31 := by omega
    interval_cases m <;>
      first
      | omega
      | (norm_num at hp; done)
      | exact h5 (hcl _ hl 5 (by norm_num) (by norm_num) (by omega))
      | exact n7 (hcl _ hl 7 (by norm_num) (by norm_num) (by omega))

theorem mersenne_exp13 (l g : ℕ) (hl : l.Prime) (h127 : 127 < l) (hg : l + 1 = 2 ^ g) : 13 ≤ g := by
  by_contra h
  obtain rfl : l = 2 ^ g - 1 := Nat.eq_sub_of_add_eq hg
  have hg2 : g ≤ 12 := by omega
  -- g ≤ 7 contradicts 127 < l; for g = 8, ..., 12 the number 2 ^ g - 1 is not a prime
  interval_cases g <;> first | omega | exact absurd hl (by norm_num)

theorem carrier_ge_131 (l : ℕ) (hl : l.Prime) (h127 : 127 < l) (h3 : 3 ∣ l + 1) : 131 ≤ l := by
  by_contra h
  -- of 128, 129, 130 only 128 has 3 ∣ l + 1, and 128 is not a prime
  obtain rfl : l = 128 := by omega
  norm_num at hl

def pen2 (S : Finset ℕ) (c : ℕ) : ℚ :=
  if c = 11 then (if 43 ∈ S then 1 else 242 / 240)
  else if c = 23 then 368 / 366
  else if c = 31 then (if 61 ∈ S then 1 else 992 / 990)
  else if c = 43 then 602 / 600
  else if c = 47 then 752 / 750
  else if c = 61 then 488 / 486
  else if c = 71 then 284 / 282
  else if c = 127 then 1270 / 1268
  else 1

def bud2 (c : ℕ) : ℕ := if c = 71 then 2 else if c = 11 ∨ c = 23 ∨ c = 47 then 1 else 0

theorem pen2_one_le (S : Finset ℕ) (c : ℕ) : 1 ≤ pen2 S c := by
  unfold pen2
  split_ifs <;> norm_num

theorem bud2_dvd (c : ℕ) (hc : c ∈ ({11, 23, 31, 43, 47, 61, 71, 127} : Finset ℕ)) : 3 ^ bud2 c ∣ c + 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [bud2]

/-- A product over a subset `S` of the eight-element set is a product of eight factors,
one for each possible member. -/
lemma q3_prod_expand (S : Finset ℕ) (hS : S ⊆ ({11, 23, 31, 43, 47, 61, 71, 127} : Finset ℕ))
    (f : ℕ → ℚ) :
    ∏ c ∈ S, f c = (if 11 ∈ S then f 11 else 1) * ((if 23 ∈ S then f 23 else 1) *
      ((if 31 ∈ S then f 31 else 1) * ((if 43 ∈ S then f 43 else 1) *
      ((if 47 ∈ S then f 47 else 1) * ((if 61 ∈ S then f 61 else 1) *
      ((if 71 ∈ S then f 71 else 1) * (if 127 ∈ S then f 127 else 1))))))) := by
  have h : ∏ c ∈ S, f c =
      ∏ c ∈ ({11, 23, 31, 43, 47, 61, 71, 127} : Finset ℕ), if c ∈ S then f c else 1 := by
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hS]
  rw [h, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
    Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp),
    Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton]

/-- The same for a sum. -/
lemma q3_sum_expand (S : Finset ℕ) (hS : S ⊆ ({11, 23, 31, 43, 47, 61, 71, 127} : Finset ℕ))
    (f : ℕ → ℕ) :
    ∑ c ∈ S, f c = (if 11 ∈ S then f 11 else 0) + ((if 23 ∈ S then f 23 else 0) +
      ((if 31 ∈ S then f 31 else 0) + ((if 43 ∈ S then f 43 else 0) +
      ((if 47 ∈ S then f 47 else 0) + ((if 61 ∈ S then f 61 else 0) +
      ((if 71 ∈ S then f 71 else 0) + (if 127 ∈ S then f 127 else 0))))))) := by
  have h : ∑ c ∈ S, f c =
      ∑ c ∈ ({11, 23, 31, 43, 47, 61, 71, 127} : Finset ℕ), if c ∈ S then f c else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS]
  rw [h, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]

lemma q3_pen2_11 (S : Finset ℕ) : pen2 S 11 = if 43 ∈ S then 1 else 242 / 240 := by simp [pen2]
lemma q3_pen2_23 (S : Finset ℕ) : pen2 S 23 = 368 / 366 := by simp [pen2]
lemma q3_pen2_31 (S : Finset ℕ) : pen2 S 31 = if 61 ∈ S then 1 else 992 / 990 := by simp [pen2]
lemma q3_pen2_43 (S : Finset ℕ) : pen2 S 43 = 602 / 600 := by simp [pen2]
lemma q3_pen2_47 (S : Finset ℕ) : pen2 S 47 = 752 / 750 := by simp [pen2]
lemma q3_pen2_61 (S : Finset ℕ) : pen2 S 61 = 488 / 486 := by simp [pen2]
lemma q3_pen2_71 (S : Finset ℕ) : pen2 S 71 = 284 / 282 := by simp [pen2]
lemma q3_pen2_127 (S : Finset ℕ) : pen2 S 127 = 1270 / 1268 := by simp [pen2]

lemma q3_bud2_vals : bud2 11 = 1 ∧ bud2 23 = 1 ∧ bud2 31 = 0 ∧ bud2 43 = 0 ∧ bud2 47 = 1 ∧
    bud2 61 = 0 ∧ bud2 71 = 2 ∧ bud2 127 = 0 := by
  simp [bud2]

/-- The five factors that cost no budget, with 11 kept symbolic because its penalty depends on
43. The largest value is reached when 31, 43, 61 and 127 are all present. The constant is
`77/75 * 32/31 * 248/243 * 320/317`. -/
lemma q3_noncarrier (a c d f h : Prop) [Decidable a] [Decidable c] [Decidable d] [Decidable f]
    [Decidable h] :
    (if a then ((11 : ℚ) + 1) / 11 * (if d then 1 else 242 / 240) else 1) *
      (if c then ((31 : ℚ) + 1) / 31 * (if f then 1 else 992 / 990) else 1) *
      (if d then ((43 : ℚ) + 1) / 43 * (602 / 600) else 1) *
      (if f then ((61 : ℚ) + 1) / 61 * (488 / 486) else 1) *
      (if h then ((127 : ℚ) + 1) / 127 * (1270 / 1268) else 1) ≤
    (if a then 12 / 11 else 1) * (1261568 / 1155465) := by
  by_cases ha : a <;> by_cases hc : c <;> by_cases hd : d <;> by_cases hf : f <;>
    by_cases hh : h <;> simp only [ha, hc, hd, hf, hh, if_true, if_false] <;> norm_num

/-- The four members that cost budget (11, 23, 47 cost 1 and 71 costs 2) and the `m` free
units. The largest value `29360128 / 23494455` is reached at 11 and 23 with `m = 0`. -/
lemma q3_carrier (a b e g : Prop) [Decidable a] [Decidable b] [Decidable e] [Decidable g] (m : ℕ)
    (hb : (if a then 1 else 0) + (if b then 1 else 0) + (if e then 1 else 0) +
      (if g then 2 else 0) + m ≤ 2) :
    (if a then (12 : ℚ) / 11 else 1) * (1261568 / 1155465) *
      ((if b then ((23 : ℚ) + 1) / 23 * (368 / 366) else 1) *
        (if e then ((47 : ℚ) + 1) / 47 * (752 / 750) else 1) *
        (if g then ((71 : ℚ) + 1) / 71 * (284 / 282) else 1) * (132 / 130) ^ m) ≤ 5 / 4 := by
  have hm : m ≤ 2 := by omega
  by_cases ha : a <;> by_cases hb' : b <;> by_cases he : e <;> by_cases hg : g <;>
    simp only [ha, hb', he, hg, if_true, if_false] at hb ⊢ <;>
    interval_cases m <;> first | omega | norm_num

lemma q3_combine (x11 x23 x31 x43 x47 x61 x71 x127 A R : ℚ)
    (h1 : x11 * x31 * x43 * x61 * x127 ≤ A) (h0 : 0 ≤ x23 * x47 * x71 * R)
    (h2 : A * (x23 * x47 * x71 * R) ≤ 5 / 4) :
    x11 * (x23 * (x31 * (x43 * (x47 * (x61 * (x71 * x127)))))) * R ≤ 5 / 4 :=
  calc x11 * (x23 * (x31 * (x43 * (x47 * (x61 * (x71 * x127)))))) * R
      = x11 * x31 * x43 * x61 * x127 * (x23 * x47 * x71 * R) := by ring
    _ ≤ A * (x23 * x47 * x71 * R) := mul_le_mul_of_nonneg_right h1 h0
    _ ≤ 5 / 4 := h2

/-- The product of the weights times the free units is at most `5 / 4`
(the exact maximum is `29360128 / 23494455`, about `1.249662`). -/
lemma q3_key (S : Finset ℕ) (hS : S ⊆ ({11, 23, 31, 43, 47, 61, 71, 127} : Finset ℕ)) (m : ℕ)
    (hb : (∑ c ∈ S, bud2 c) + m ≤ 2) :
    (∏ c ∈ S, (((c : ℚ) + 1) / c * pen2 S c)) * (132 / 130) ^ m ≤ 5 / 4 := by
  rw [q3_sum_expand S hS] at hb
  rw [q3_prod_expand S hS]
  simp only [q3_bud2_vals] at hb
  simp only [q3_pen2_11, q3_pen2_23, q3_pen2_31, q3_pen2_43, q3_pen2_47, q3_pen2_61, q3_pen2_71,
    q3_pen2_127, Nat.cast_ofNat]
  exact q3_combine _ _ _ _ _ _ _ _ _ _
    (q3_noncarrier (11 ∈ S) (31 ∈ S) (43 ∈ S) (61 ∈ S) (127 ∈ S)) (by positivity)
    (q3_carrier (11 ∈ S) (23 ∈ S) (47 ∈ S) (71 ∈ S) m (by omega))

theorem final_num2 (p m : ℕ) (S : Finset ℕ)
    (hS : S ⊆ ({11, 23, 31, 43, 47, 61, 71, 127} : Finset ℕ))
    (hp : 400 < p) (hb : (∑ c ∈ S, bud2 c) + m ≤ 2) :
    (2048 / 2047 : ℚ) * (804 / 802) * (∏ c ∈ S, (((c : ℚ) + 1) / c * pen2 S c)) * (132 / 130) ^ m
        * ((2 : ℚ) ^ p + 1) * 8 ^ 2 < 9 ^ 2 * 2 ^ p := by
  have hx : (2 : ℚ) ^ 12 ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) (by omega)
  have hx1 : (0 : ℚ) ≤ 2 ^ p + 1 := by positivity
  linarith [mul_le_mul_of_nonneg_right (q3_key S hS m hb) hx1]

/-- Two odd primes: if `r ∣ p + 1` then `p + 1` is an even multiple of `r`, so `2 * r ≤ p + 1`. -/
lemma q4_tail_bound_two_mul_le {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hr : r.Prime) (hr3 : 3 < r)
    (hd : r ∣ p + 1) : 2 * r ≤ p + 1 := by
  obtain ⟨k, hk⟩ := hd
  have hpo := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hro := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl <;> omega
  calc 2 * r = r * 2 := Nat.mul_comm 2 r
    _ ≤ r * k := Nat.mul_le_mul_left r hk2
    _ = p + 1 := hk.symm

/-- The edge inequality `C x ≤ A y`, where `C x = (x + 1) / (x - 1)` and `A y = y / (y - 1)`. -/
lemma q4_tail_bound_edge {x y : ℚ} (hy : 3 < y) (h : 2 * y ≤ x + 1) :
    (x + 1) / (x - 1) ≤ y / (y - 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- Leaf bound: the product of `(p + 1) / p` over `T` is at most the product of
`(p + 1) / (p - 1)` over the members of `T` that have no child in `T`. -/
theorem q4_tail_bound (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime ∧ 3 < p)
    (uniq : ∀ r ∈ T, ∀ p ∈ T, ∀ q ∈ T, r ∣ p + 1 → r ∣ q + 1 → p = q) :
    (∏ p ∈ T, ((p : ℚ) + 1) / p) ≤
      ∏ p ∈ T.filter (fun p => ∀ r ∈ T, ¬ r ∣ p + 1), ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have h3 : ∀ p ∈ T, (3 : ℚ) < p := fun p h => by exact_mod_cast (hp p h).2
  have hC0 : ∀ p ∈ T, (0 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := fun p h =>
    div_nonneg (by linarith [h3 p h]) (by linarith [h3 p h])
  have hA1 : ∀ r ∈ T, (1 : ℚ) ≤ (r : ℚ) / ((r : ℚ) - 1) := fun r h => by
    rw [one_le_div₀ (by linarith [h3 r h])]
    linarith
  -- leaves times non-leaves: `(∏_L C) * (∏_U C) = ∏_T C`
  have hsplit := prod_filter_mul_prod_filter_not T (fun p => ∀ r ∈ T, ¬ r ∣ p + 1)
    (fun p : ℕ => ((p : ℚ) + 1) / ((p : ℚ) - 1))
  set U := T.filter (fun p => ¬ ∀ r ∈ T, ¬ r ∣ p + 1)
  have hUT : ∀ p ∈ U, p ∈ T := fun p h => (mem_filter.mp h).1
  -- every non-leaf `p` has a parent `f p ∈ T` dividing `p + 1`
  have hpar : ∀ p ∈ U, ∃ r, r ∈ T ∧ r ∣ p + 1 := by
    intro p hpU
    by_contra hno
    exact (mem_filter.mp hpU).2 fun r hr hd => hno ⟨r, hr, hd⟩
  choose! f hfT hfd using hpar
  have hinj : Set.InjOn f U := fun p hpU q hqU he =>
    uniq (f p) (hfT p hpU) p (hUT p hpU) q (hUT q hqU) (hfd p hpU) (he ▸ hfd q hqU)
  have himg : U.image f ⊆ T := image_subset_iff.mpr hfT
  have hedge : ∀ p ∈ U, ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ (f p : ℚ) / ((f p : ℚ) - 1) := by
    intro p hpU
    have h2 := q4_tail_bound_two_mul_le (hp p (hUT p hpU)).1 (hp p (hUT p hpU)).2
      (hp _ (hfT p hpU)).1 (hp _ (hfT p hpU)).2 (hfd p hpU)
    exact q4_tail_bound_edge (h3 _ (hfT p hpU)) (by exact_mod_cast h2)
  -- charge each non-leaf to its parent: `∏_U C ≤ ∏_T A`
  have hcharge : ∏ p ∈ U, ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ ∏ r ∈ T, (r : ℚ) / ((r : ℚ) - 1) :=
    calc ∏ p ∈ U, ((p : ℚ) + 1) / ((p : ℚ) - 1)
        ≤ ∏ p ∈ U, (f p : ℚ) / ((f p : ℚ) - 1) :=
          prod_le_prod (fun p hpU => hC0 p (hUT p hpU)) hedge
      _ = ∏ r ∈ U.image f, (r : ℚ) / ((r : ℚ) - 1) :=
          (prod_image (f := fun r : ℕ => (r : ℚ) / ((r : ℚ) - 1)) hinj).symm
      _ ≤ ∏ r ∈ T, (r : ℚ) / ((r : ℚ) - 1) :=
          prod_le_prod_of_subset_of_one_le himg
            (fun r hr => zero_le_one.trans (hA1 r (himg hr))) (fun r hr _ => hA1 r hr)
  -- `(p + 1) / p = C p / A p`, so `∏_T (p + 1) / p = (∏_T C) / (∏_T A)`
  have hratio : ∏ p ∈ T, ((p : ℚ) + 1) / p =
      (∏ p ∈ T, ((p : ℚ) + 1) / ((p : ℚ) - 1)) / ∏ r ∈ T, (r : ℚ) / ((r : ℚ) - 1) := by
    rw [← prod_div_distrib]
    refine prod_congr rfl fun p hpT => (div_div_div_cancel_right₀ ?_ _ _).symm
    exact sub_ne_zero.mpr (by linarith [h3 p hpT] : (1 : ℚ) < p).ne'
  have hApos : (0 : ℚ) < ∏ r ∈ T, (r : ℚ) / ((r : ℚ) - 1) :=
    prod_pos fun r hr => zero_lt_one.trans_le (hA1 r hr)
  rw [hratio, div_le_iff₀ hApos, ← hsplit]
  exact mul_le_mul_of_nonneg_left hcharge
    (prod_nonneg fun p hpL => hC0 p (mem_filter.mp hpL).1)

/-- Weierstrass product inequality: for numbers in [0,1], 1 - sum ≤ product of (1 - x). -/
theorem q4_one_sub_sum_le_prod (s : Finset ℕ) (x : ℕ → ℚ) (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hxa := hx a (mem_insert_self a s)
    have hs : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1 := fun i hi => hx i (mem_insert_of_mem hi)
    have hS : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i hi => (hs i hi).1
    rw [prod_insert ha, sum_insert ha]
    linarith [mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr hxa.2), mul_nonneg hxa.1 hS]

/-- Distinct exponents, all at least 13: the sum of (1/2)^e is at most 1/4096. -/
theorem q4_half_pow_sum_le (G : Finset ℕ) (hG : ∀ e ∈ G, 13 ≤ e) :
    ∑ e ∈ G, (1 / 2 : ℚ) ^ e ≤ 1 / 4096 := by
  have hA : G ⊆ Ico 13 (G.sup id + 1) := fun e he =>
    mem_Ico.mpr ⟨hG e he, Nat.lt_succ_of_le (le_sup (f := id) he)⟩
  calc ∑ e ∈ G, (1 / 2 : ℚ) ^ e ≤ ∑ e ∈ Ico 13 (G.sup id + 1), (1 / 2 : ℚ) ^ e :=
        sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => by positivity)
    _ ≤ (1 / 2 : ℚ) ^ 13 / (1 - 1 / 2) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = 1 / 4096 := by norm_num

/-- Distinct exponents, all at least 13: the product of 2^e / (2^e - 2) is at most 2048/2047. -/
theorem q4_mersenne_prod (G : Finset ℕ) (hG : ∀ e ∈ G, 13 ≤ e) :
    ∏ e ∈ G, ((2 : ℚ) ^ e / ((2 : ℚ) ^ e - 2)) ≤ 2048 / 2047 := by
  have h8192 : ∀ e ∈ G, (8192 : ℚ) ≤ 2 ^ e := fun e he => by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (hG e he)
    linarith
  have hx : ∀ e ∈ G, 0 ≤ 2 * (1 / 2 : ℚ) ^ e ∧ 2 * (1 / 2 : ℚ) ^ e ≤ 1 := fun e he => by
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℚ) ≤ 1 / 2) (by norm_num) (hG e he)
    exact ⟨by positivity, by linarith⟩
  have hQ := q4_one_sub_sum_le_prod G (fun e => 2 * (1 / 2 : ℚ) ^ e) hx
  rw [← mul_sum] at hQ
  have hS := q4_half_pow_sum_le G hG
  have hPQ : (∏ e ∈ G, ((2 : ℚ) ^ e / ((2 : ℚ) ^ e - 2))) *
      ∏ e ∈ G, (1 - 2 * (1 / 2 : ℚ) ^ e) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun e he => ?_
    have h1 : (2 : ℚ) ^ e - 2 ≠ 0 := by linarith [h8192 e he]
    rw [one_div_pow]
    field_simp
  have hP0 : 0 ≤ ∏ e ∈ G, ((2 : ℚ) ^ e / ((2 : ℚ) ^ e - 2)) :=
    prod_nonneg fun e he => div_nonneg (by positivity) (by linarith [h8192 e he])
  have hQ' : (2047 / 2048 : ℚ) ≤ ∏ e ∈ G, (1 - 2 * (1 / 2 : ℚ) ^ e) := by linarith
  linarith [mul_le_mul_of_nonneg_left hQ' hP0]

/-- Leaves `l` where 2 is the only prime factor of `l + 1` and every exponent `e` with
`l + 1 = 2 ^ e` is at least 13: the product of `(l + 1) / (l - 1)` is at most 2048/2047. -/
theorem q4_mer_bound (M : Finset ℕ)
    (hM : ∀ l ∈ M, (∀ s : ℕ, s.Prime → s ∣ l + 1 → s = 2) ∧
      ∀ e : ℕ, l + 1 = 2 ^ e → 13 ≤ e) :
    ∏ l ∈ M, ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ 2048 / 2047 := by
  have hpow : ∀ l ∈ M, ∃ e : ℕ, 13 ≤ e ∧ l + 1 = 2 ^ e := fun l hl => by
    have e := Nat.eq_prime_pow_of_unique_prime_dvd (n := l + 1) (p := 2) (by omega)
      (fun hs hd => (hM l hl).1 _ hs hd)
    exact ⟨_, (hM l hl).2 _ e, e⟩
  choose! e he13 hee using hpow
  have hinj : Set.InjOn e M := fun a ha b hb hab =>
    Nat.add_right_cancel ((hee a ha).trans ((congrArg (fun x => 2 ^ x) hab).trans (hee b hb).symm))
  have he : ∀ l ∈ M, ((l : ℚ) + 1) / ((l : ℚ) - 1) = (2 : ℚ) ^ e l / ((2 : ℚ) ^ e l - 2) :=
    fun l hl => by
      have h : (l : ℚ) + 1 = 2 ^ e l := by exact_mod_cast hee l hl
      have h2 : (l : ℚ) - 1 = 2 ^ e l - 2 := by linarith
      rw [h, h2]
  calc ∏ l ∈ M, ((l : ℚ) + 1) / ((l : ℚ) - 1)
      = ∏ l ∈ M, (2 : ℚ) ^ e l / ((2 : ℚ) ^ e l - 2) := prod_congr rfl he
    _ = ∏ x ∈ M.image e, (2 : ℚ) ^ x / ((2 : ℚ) ^ x - 2) :=
        (prod_image (f := fun x : ℕ => (2 : ℚ) ^ x / ((2 : ℚ) ^ x - 2)) hinj).symm
    _ ≤ 2048 / 2047 := q4_mersenne_prod _ fun x hx => by
        obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
        exact he13 l hl

/-- Leaves with a child in `S`: charge each leaf to one child. Distinct leaves get distinct
children, so the product of `(l + 1) / (l - 1)` is at most the product of `g` over `S`. -/
theorem q4_sup_bound (P S : Finset ℕ) (g : ℕ → ℚ) (hg1 : ∀ c, 1 ≤ g c)
    (hP : ∀ l ∈ P, 1 < l)
    (hex : ∀ l ∈ P, ∃ c, c ∈ S ∧ c ∣ l + 1 ∧ ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ g c)
    (uniq : ∀ c ∈ S, ∀ a ∈ P, ∀ b ∈ P, c ∣ a + 1 → c ∣ b + 1 → a = b) :
    ∏ l ∈ P, ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ ∏ c ∈ S, g c := by
  choose! f hfS hfd hfg using hex
  have hinj : Set.InjOn f P := fun a ha b hb he =>
    uniq (f a) (hfS a ha) a ha b hb (hfd a ha) (he ▸ hfd b hb)
  have himg : P.image f ⊆ S := image_subset_iff.mpr hfS
  have h0 : ∀ l ∈ P, (0 : ℚ) ≤ ((l : ℚ) + 1) / ((l : ℚ) - 1) := fun l hl => by
    have h : (1 : ℚ) < l := by exact_mod_cast hP l hl
    exact div_nonneg (by linarith) (by linarith)
  calc ∏ l ∈ P, ((l : ℚ) + 1) / ((l : ℚ) - 1)
      ≤ ∏ l ∈ P, g (f l) := prod_le_prod h0 hfg
    _ = ∏ c ∈ P.image f, g c := (prod_image (f := fun c : ℕ => g c) hinj).symm
    _ ≤ ∏ c ∈ S, g c :=
        prod_le_prod_of_subset_of_one_le himg
          (fun c _ => zero_le_one.trans (hg1 c)) (fun c _ _ => hg1 c)

theorem leaf_product_bound2 (T : Finset ℕ) (hT : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T)
    (uniq : ∀ r ∈ T, ∀ a ∈ T, ∀ b ∈ T, r ∣ a + 1 → r ∣ b + 1 → a = b)
    (hmer : ∀ l ∈ T, 127 < l → ∀ g : ℕ, l + 1 = 2 ^ g → 13 ≤ g)
    (g : ℕ → ℚ) (hg1 : ∀ c, 1 ≤ g c)
    (hg : ∀ c ∈ T, c ≤ 127 → ∀ l ∈ T, 127 < l → c ∣ l + 1 → ¬ 3 ∣ l + 1 →
      ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ g c) :
    ∃ Car : Finset ℕ, Car ⊆ T ∧ (∀ l ∈ Car, 127 < l ∧ 3 ∣ l + 1) ∧
      (∏ r ∈ T, ((r : ℚ) + 1) / r) ≤
        (2048 / 2047) * (∏ c ∈ T.filter (fun c => c ≤ 127), (((c : ℚ) + 1) / c * g c)) *
          ∏ l ∈ Car, (((l : ℚ) + 1) / ((l : ℚ) - 1)) := by
  -- S: members up to 127, F: members above 127
  have hsplitT := prod_filter_mul_prod_filter_not T (fun c => c ≤ 127)
    (fun r : ℕ => ((r : ℚ) + 1) / r)
  set S := T.filter (fun c => c ≤ 127)
  set F := T.filter (fun c => ¬ c ≤ 127)
  have hS : ∀ c ∈ S, c ∈ T ∧ c ≤ 127 := fun c h => mem_filter.mp h
  have hF : ∀ l ∈ F, l ∈ T ∧ 127 < l := fun l h =>
    ⟨(mem_filter.mp h).1, not_le.mp (mem_filter.mp h).2⟩
  -- step 1: leaf bound on F
  have hW := q4_tail_bound F (fun p hp => hT p (hF p hp).1)
    (fun r hr p hp q hq => uniq r (hF r hr).1 p (hF p hp).1 q (hF q hq).1)
  set LF := F.filter (fun l => ∀ r ∈ F, ¬ r ∣ l + 1)
  have hLF : ∀ l ∈ LF, l ∈ F ∧ ∀ r ∈ F, ¬ r ∣ l + 1 := fun l h => mem_filter.mp h
  have hLT : ∀ l ∈ LF, l ∈ T ∧ 127 < l := fun l h => hF l (hLF l h).1
  -- step 2: split the leaves of F into Car, Sup, Mer
  have hsplit1 := prod_filter_mul_prod_filter_not LF (fun l => 3 ∣ l + 1)
    (fun l : ℕ => ((l : ℚ) + 1) / ((l : ℚ) - 1))
  set Car := LF.filter (fun l => 3 ∣ l + 1)
  set Rest := LF.filter (fun l => ¬ 3 ∣ l + 1)
  have hCar : ∀ l ∈ Car, l ∈ LF ∧ 3 ∣ l + 1 := fun l h => mem_filter.mp h
  have hRest : ∀ l ∈ Rest, l ∈ LF ∧ ¬ 3 ∣ l + 1 := fun l h => mem_filter.mp h
  have hsplit2 := prod_filter_mul_prod_filter_not Rest (fun l => ∃ c ∈ S, c ∣ l + 1)
    (fun l : ℕ => ((l : ℚ) + 1) / ((l : ℚ) - 1))
  set Sup := Rest.filter (fun l => ∃ c ∈ S, c ∣ l + 1)
  set Mer := Rest.filter (fun l => ¬ ∃ c ∈ S, c ∣ l + 1)
  have hSup : ∀ l ∈ Sup, l ∈ Rest ∧ ∃ c ∈ S, c ∣ l + 1 := fun l h => mem_filter.mp h
  have hMer : ∀ l ∈ Mer, l ∈ Rest ∧ ¬ ∃ c ∈ S, c ∣ l + 1 := fun l h => mem_filter.mp h
  -- step 3: Mer. Every prime factor of l + 1 is 2, and the exponent is at least 13.
  have hmerb : ∏ l ∈ Mer, ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ 2048 / 2047 := by
    refine q4_mer_bound Mer fun l hl => ?_
    have hlR := hRest l (hMer l hl).1
    have hlT := hLT l hlR.1
    refine ⟨fun s hs hd => ?_, hmer l hlT.1 hlT.2⟩
    by_contra hs2
    have hs3 : s ≠ 3 := fun h => hlR.2 (h ▸ hd)
    have hs4 : 3 < s := by
      have := hs.two_le
      omega
    have hsT : s ∈ T := hcl l hlT.1 s hs hs4 hd
    by_cases h127 : s ≤ 127
    · exact (hMer l hl).2 ⟨s, mem_filter.mpr ⟨hsT, h127⟩, hd⟩
    · exact (hLF l hlR.1).2 s (mem_filter.mpr ⟨hsT, h127⟩) hd
  -- step 4: Sup. Charge each leaf to a child in S.
  have hsup : ∏ l ∈ Sup, ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ ∏ c ∈ S, g c := by
    refine q4_sup_bound Sup S g hg1 (fun l hl => ?_) (fun l hl => ?_) (fun c hc a ha b hb => ?_)
    · have := (hLT l (hRest l (hSup l hl).1).1).2
      omega
    · obtain ⟨c, hc, hd⟩ := (hSup l hl).2
      have hlR := hRest l (hSup l hl).1
      have hl' := hLT l hlR.1
      exact ⟨c, hc, hd, hg c (hS c hc).1 (hS c hc).2 l hl'.1 hl'.2 hd hlR.2⟩
    · exact uniq c (hS c hc).1 a (hLT a (hRest a (hSup a ha).1).1).1
        b (hLT b (hRest b (hSup b hb).1).1).1
  -- step 5: combine
  have hC0 : ∀ l ∈ LF, (0 : ℚ) ≤ ((l : ℚ) + 1) / ((l : ℚ) - 1) := fun l hl => by
    have h : (127 : ℚ) < l := by exact_mod_cast (hLT l hl).2
    exact div_nonneg (by linarith) (by linarith)
  have hmer0 : (0 : ℚ) ≤ ∏ l ∈ Mer, ((l : ℚ) + 1) / ((l : ℚ) - 1) :=
    prod_nonneg fun l hl => hC0 l (hRest l (hMer l hl).1).1
  have hcar0 : (0 : ℚ) ≤ ∏ l ∈ Car, ((l : ℚ) + 1) / ((l : ℚ) - 1) :=
    prod_nonneg fun l hl => hC0 l (hCar l hl).1
  have hG0 : (0 : ℚ) ≤ ∏ c ∈ S, g c := prod_nonneg fun c _ => zero_le_one.trans (hg1 c)
  have hA0 : (0 : ℚ) ≤ ∏ c ∈ S, ((c : ℚ) + 1) / c := prod_nonneg fun c _ => by positivity
  have hrest : ∏ l ∈ Rest, ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤
      (∏ c ∈ S, g c) * (2048 / 2047) := by
    rw [← hsplit2]
    exact mul_le_mul hsup hmerb hmer0 hG0
  have hleaf : ∏ l ∈ LF, ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤
      (∏ l ∈ Car, ((l : ℚ) + 1) / ((l : ℚ) - 1)) * ((∏ c ∈ S, g c) * (2048 / 2047)) := by
    rw [← hsplit1]
    exact mul_le_mul_of_nonneg_left hrest hcar0
  refine ⟨Car, fun l hl => (hLT l (hCar l hl).1).1,
    fun l hl => ⟨(hLT l (hCar l hl).1).2, (hCar l hl).2⟩, ?_⟩
  rw [← hsplitT]
  calc (∏ c ∈ S, ((c : ℚ) + 1) / c) * ∏ r ∈ F, ((r : ℚ) + 1) / r
      ≤ (∏ c ∈ S, ((c : ℚ) + 1) / c) *
          ((∏ l ∈ Car, ((l : ℚ) + 1) / ((l : ℚ) - 1)) *
            ((∏ c ∈ S, g c) * (2048 / 2047))) :=
        mul_le_mul_of_nonneg_left (hW.trans hleaf) hA0
    _ = 2048 / 2047 * (∏ c ∈ S, (((c : ℚ) + 1) / c * g c)) *
          ∏ l ∈ Car, (((l : ℚ) + 1) / ((l : ℚ) - 1)) := by
        rw [prod_mul_distrib]
        ring

end OMA.K2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro p hp h400 h3 T hT E
  by_contra h5
  have hT' : ∀ r ∈ T, r.Prime ∧ 3 < r := fun r hr => ⟨(hT r hr).1, (hT r hr).2.1⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  -- x ↦ (x + 1) / (x - 1) is decreasing for x > 1
  have key : ∀ l L : ℕ, 1 < L → L ≤ l →
      ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ ((L : ℚ) + 1) / ((L : ℚ) - 1) := by
    intro l L hL hLl
    have h1 : (1 : ℚ) < L := by exact_mod_cast hL
    have h2 : (L : ℚ) ≤ l := by exact_mod_cast hLl
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  -- step 1: closure, unique parents, and a member q0 > 800 with 3 ∣ q0 + 1
  have hcl := OMA.K2.closure hT' E
  have uniq := OMA.K2.uniq_parent hT' E
  obtain ⟨q0, hq0T, hq0, hq03⟩ := OMA.K2.root_carrier hT' hp h400 h3 E
  -- step 2: q0 uses one unit of the 3-adic budget 2 * 2 - 1, so every set without q0 has 2 left
  have budget : ∀ C : Finset ℕ, C ⊆ T → q0 ∉ C → ∀ b : ℕ → ℕ, (∀ c ∈ C, 3 ^ b c ∣ c + 1) →
      (∑ c ∈ C, b c) ≤ 2 := by
    intro C hC hq0C b hb
    have h := OMA.K2.three_budget (k := 2) hT' hodd E (insert q0 C) (insert_subset hq0T hC)
      (fun c => if c = q0 then 1 else b c) (fun c hc => by
        by_cases hcq : c = q0
        · simp only [if_pos hcq, pow_one]
          rw [hcq]
          exact hq03
        · simp only [if_neg hcq]
          exact hb c (mem_of_mem_insert_of_ne hc hcq))
    have e : ∑ c ∈ C, (if c = q0 then 1 else b c) = ∑ c ∈ C, b c :=
      sum_congr rfl fun c hc => if_neg fun h' : c = q0 => hq0C (h' ▸ hc)
    rw [sum_insert hq0C, e, if_pos rfl] at h
    omega
  -- step 3: 53 and 107 are not members, because 27 divides 54 and 108
  have h53 : 53 ∉ T := fun h => by
    have hb := budget {53} (singleton_subset_iff.mpr h) (by rw [mem_singleton]; omega)
      (fun _ => 3) (fun c hc => by rw [mem_singleton.mp hc]; norm_num)
    rw [sum_singleton] at hb
    omega
  have h107 : 107 ∉ T := fun h => by
    have hb := budget {107} (singleton_subset_iff.mpr h) (by rw [mem_singleton]; omega)
      (fun _ => 3) (fun c hc => by rw [mem_singleton.mp hc]; norm_num)
    rw [sum_singleton] at hb
    omega
  -- step 4: the members up to 127 lie in the eight-element set
  have hSU := OMA.K2.small_members2 T hT hcl h5 h53 h107
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℕ, S = T.filter (fun c => c ≤ 127) := ⟨_, rfl⟩
  have hSmem : ∀ c, c ∈ S → c ∈ T ∧ c ≤ 127 := fun c hc => by
    rw [hSdef] at hc
    exact mem_filter.mp hc
  have hS : S ⊆ ({11, 23, 31, 43, 47, 61, 71, 127} : Finset ℕ) := fun c hc =>
    hSU c (hSmem c hc).1 (hSmem c hc).2
  -- step 5: a member l > 127 with the child c and 3 ∤ l + 1 has (l + 1) / (l - 1) ≤ pen2 S c
  have hg : ∀ c ∈ T, c ≤ 127 → ∀ l ∈ T, 127 < l → c ∣ l + 1 → ¬ 3 ∣ l + 1 →
      ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ OMA.K2.pen2 S c := by
    intro c hc hc127 l hl hl127 hd hn3
    have n7 : 7 ∉ T := fun h => (hT 7 h).2.2 (by simp)
    have hc8 := hSU c hc hc127
    simp only [mem_insert, mem_singleton] at hc8
    rcases hc8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases h43 : 43 ∈ S
      · have hl43 : 43 = l := uniq 11 hc 43 (hSmem 43 h43).1 l hl (by norm_num) hd
        omega
      · refine (key l 241 (by norm_num) (OMA.K2.ncparent 11 241 T hT hcl h5 n7 (by decide) l hl hl127 hd hn3)).trans ?_
        rw [OMA.K2.q3_pen2_11, if_neg h43]
        norm_num
    · refine (key l 367 (by norm_num)
        (OMA.K2.ncparent 23 367 T hT hcl h5 n7 (by decide) l hl hl127 hd hn3)).trans ?_
      rw [OMA.K2.q3_pen2_23]
      norm_num
    · by_cases h61 : 61 ∈ S
      · have hl61 : 61 = l := uniq 31 hc 61 (hSmem 61 h61).1 l hl (by norm_num) hd
        omega
      · refine (key l 991 (by norm_num)
          (OMA.K2.ncparent 31 991 T hT hcl h5 n7 (by decide) l hl hl127 hd hn3)).trans ?_
        rw [OMA.K2.q3_pen2_31, if_neg h61]
        norm_num
    · refine (key l 601 (by norm_num) (OMA.K2.ncparent 43 601 T hT hcl h5 n7 (by decide) l hl hl127 hd hn3)).trans ?_
      rw [OMA.K2.q3_pen2_43]
      norm_num
    · refine (key l 751 (by norm_num) (OMA.K2.ncparent 47 751 T hT hcl h5 n7 (by decide) l hl hl127 hd hn3)).trans ?_
      rw [OMA.K2.q3_pen2_47]
      norm_num
    · refine (key l 487 (by norm_num) (OMA.K2.ncparent 61 487 T hT hcl h5 n7 (by decide) l hl hl127 hd hn3)).trans ?_
      rw [OMA.K2.q3_pen2_61]
      norm_num
    · refine (key l 283 (by norm_num) (OMA.K2.ncparent 71 283 T hT hcl h5 n7 (by decide) l hl hl127 hd hn3)).trans ?_
      rw [OMA.K2.q3_pen2_71]
      norm_num
    · refine (key l 1269 (by norm_num)
        (OMA.K2.ncparent 127 1269 T hT hcl h5 n7 (by decide) l hl hl127 hd hn3)).trans ?_
      rw [OMA.K2.q3_pen2_127]
      norm_num
  -- step 6: the leaf bound, with the set Car of leaves above 127 that carry a factor 3
  have hmer : ∀ l ∈ T, 127 < l → ∀ g : ℕ, l + 1 = 2 ^ g → 13 ≤ g := fun l hl h127 g hlg =>
    OMA.K2.mersenne_exp13 l g (hT l hl).1 h127 hlg
  obtain ⟨Car, hCarT, hCar, hW⟩ :=
    OMA.K2.leaf_product_bound2 T hT' hcl uniq hmer (OMA.K2.pen2 S) (OMA.K2.pen2_one_le S) hg
  rw [← hSdef] at hW
  -- step 7: the factor of q0 is at most 804 / 802, each other factor of Car at most 132 / 130
  have hC0 : ∀ l ∈ Car, (0 : ℚ) ≤ ((l : ℚ) + 1) / ((l : ℚ) - 1) := fun l hl => by
    have h : (127 : ℚ) < l := by exact_mod_cast (hCar l hl).1
    exact div_nonneg (by linarith) (by linarith)
  have hE : ∏ l ∈ Car.erase q0, ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤
      (132 / 130 : ℚ) ^ (Car.erase q0).card :=
    calc ∏ l ∈ Car.erase q0, ((l : ℚ) + 1) / ((l : ℚ) - 1)
        ≤ ∏ _l ∈ Car.erase q0, (132 / 130 : ℚ) :=
          prod_le_prod (fun l hl => hC0 l (mem_of_mem_erase hl)) fun l hl => by
            have hl' := hCar l (mem_of_mem_erase hl)
            exact (key l 131 (by norm_num) (OMA.K2.carrier_ge_131 l
              (hT' l (hCarT (mem_of_mem_erase hl))).1 hl'.1 hl'.2)).trans (by norm_num)
      _ = (132 / 130 : ℚ) ^ (Car.erase q0).card := prod_const _
  have hcar : ∏ l ∈ Car, ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤
      804 / 802 * (132 / 130 : ℚ) ^ (Car.erase q0).card := by
    by_cases hq : q0 ∈ Car
    · have hsplit := mul_prod_erase Car (fun l : ℕ => ((l : ℚ) + 1) / ((l : ℚ) - 1)) hq
      rw [← hsplit]
      exact mul_le_mul ((key q0 803 (by norm_num) (by omega)).trans (by norm_num)) hE
        (prod_nonneg fun l hl => hC0 l (mem_of_mem_erase hl)) (by norm_num)
    · rw [erase_eq_of_notMem hq] at hE ⊢
      have h0 : (0 : ℚ) ≤ (132 / 130 : ℚ) ^ Car.card := by positivity
      linarith
  -- step 8: the 3-adic budget over S and Car without q0
  have hdisj : Disjoint S (Car.erase q0) := disjoint_left.mpr fun c hcS hcC => by
    have h1 := (hSmem c hcS).2
    have h2 := (hCar c (mem_of_mem_erase hcC)).1
    omega
  have hbud := budget (S ∪ Car.erase q0)
    (union_subset (fun c hc => (hSmem c hc).1) ((erase_subset _ _).trans hCarT))
    (fun h => by
      rcases mem_union.mp h with h | h
      · have h1 := (hSmem q0 h).2
        omega
      · exact notMem_erase q0 Car h)
    (fun c => if c ≤ 127 then OMA.K2.bud2 c else 1)
    (fun c hc => by
      rcases mem_union.mp hc with h | h
      · simp only [if_pos (hSmem c h).2]
        exact OMA.K2.bud2_dvd c (hS h)
      · have hc' := hCar c (mem_of_mem_erase h)
        simp only [if_neg (not_le.mpr hc'.1), pow_one]
        exact hc'.2)
  have e1 : ∑ c ∈ S, (if c ≤ 127 then OMA.K2.bud2 c else 1) = ∑ c ∈ S, OMA.K2.bud2 c :=
    sum_congr rfl fun c hc => if_pos (hSmem c hc).2
  have e2 : ∑ c ∈ Car.erase q0, (if c ≤ 127 then OMA.K2.bud2 c else 1) = (Car.erase q0).card := by
    rw [card_eq_sum_ones]
    exact sum_congr rfl fun c hc => if_neg (not_le.mpr (hCar c (mem_of_mem_erase hc)).1)
  rw [sum_union hdisj, e1, e2] at hbud
  -- step 9: the weight identity contradicts the numeric inequality
  have hweq := OMA.K2.weight_eq (k := 2) hT' (by omega) E
  have hfin := OMA.K2.final_num2 p (Car.erase q0).card S hS h400 hbud
  have hP0 : (0 : ℚ) ≤ 2048 / 2047 * ∏ c ∈ S, (((c : ℚ) + 1) / c * OMA.K2.pen2 S c) :=
    mul_nonneg (by norm_num) (prod_nonneg fun c _ =>
      mul_nonneg (by positivity) (zero_le_one.trans (OMA.K2.pen2_one_le S c)))
  have hpos : (0 : ℚ) ≤ ((2 : ℚ) ^ p + 1) * 8 ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_right (hW.trans (mul_le_mul_of_nonneg_left hcar hP0)) hpos
  linarith
