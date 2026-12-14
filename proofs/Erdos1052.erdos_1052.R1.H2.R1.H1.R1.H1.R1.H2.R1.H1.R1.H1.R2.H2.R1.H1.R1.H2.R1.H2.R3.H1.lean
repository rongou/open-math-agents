import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R3
import Mathlib

/-!
For `k = 4` every solution of the balance contains the primes 5 and 11.
Part 1 (namespace `OMA.K5`): 5 is a member. Part 2 (namespace `OMA.K4`): with 5 present, 11 is a member.
Both parts are weight bounds with cutoff 127: the leaf product bound above the cutoff and exact rational
arithmetic below it.
Part 3 (namespace `OMA.K4b`, same method): with 5 and 11 present, at least two of 19, 23, 31 are members.
-/

open Finset

namespace OMA.K5

/-- A prime other than 2 and 3 that divides `2 ^ n * 9 ^ k * ∏ T` is a member of `T`. -/
lemma g1_mem_of_prime_dvd {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime ∧ 3 < r) {n k d : ℕ}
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
lemma g1_no_sq {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime ∧ 3 < r) {n k c : ℕ} (hc : c ∈ T)
    (h : c * c ∣ 2 ^ n * 9 ^ k * ∏ r ∈ T, r) : False := by
  have hcp := (hT c hc).1
  have hc3 := (hT c hc).2
  have hR : ∏ r ∈ T, r = c * ∏ r ∈ T.erase c, r := (mul_prod_erase T (fun r => r) hc).symm
  rw [hR, mul_left_comm] at h
  have h' : c ∣ 2 ^ n * 9 ^ k * ∏ r ∈ T.erase c, r := Nat.dvd_of_mul_dvd_mul_left hcp.pos h
  exact notMem_erase c T
    (g1_mem_of_prime_dvd (fun r hr => hT r (mem_of_mem_erase hr)) hcp (by omega) (by omega) h')

theorem closure {p k : ℕ} {T : Finset ℕ} (hT : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (E : (2 ^ p + 1) * (∏ r ∈ T, (r + 1)) = 2 ^ (p - 3 * k) * 9 ^ k * (∏ r ∈ T, r)) :
    ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T := by
  intro r hr s hs hs3 hsr
  refine g1_mem_of_prime_dvd hT hs (by omega) (by omega) (n := p - 3 * k) (k := k) ?_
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
  refine g1_no_sq hT hr (n := p - 3 * k) (k := k) ?_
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

set_option maxHeartbeats 1000000 in
theorem small_members (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T)
    (h5 : 5 ∉ T) :
    ∀ r ∈ T, r ≤ 127 → r ∈ ({11, 23, 31, 43, 47, 53, 61, 71, 107, 127} : Finset ℕ) := by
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
  -- 124 cases: excluded prime, or not a prime, or one of the ten listed values
  interval_cases r <;> first | contradiction | (norm_num at hp; done) | simp

theorem parent_31 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 31 ∣ l + 1 → 557 ≤ l := by
  intro l hl h127 hd
  have hp := (hT l hl).1
  have n7 : 7 ∉ T := fun h => (hT 7 h).2.2 (by simp)
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 31 * m - 1 := by omega
  have hm1 : 5 ≤ m := by omega
  have hm2 : m ≤ 17 := by omega
  -- m = 14 gives the prime 433, and 434 = 7 * 62 puts 7 in T; every other value is not a prime
  interval_cases m <;>
    first
    | (norm_num at hp; done)
    | exact n7 (hcl _ hl 7 (by norm_num) (by norm_num) (by norm_num))

theorem parent_43 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 43 ∣ l + 1 → 257 ≤ l := by
  intro l hl h127 hd
  -- hcl is not needed here: no candidate below the bound is a prime.
  -- The next line only stops the unused-variable warning, so that the compile output stays empty.
  have _ := hcl
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 43 * m - 1 := by omega
  have hm1 : 3 ≤ m := by omega
  have hm2 : m ≤ 5 := by omega
  interval_cases m <;> exact absurd hp (by norm_num)

theorem parent_61 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 61 ∣ l + 1 → 487 ≤ l := by
  intro l hl h127 hd
  -- hcl is not needed here: no candidate below the bound is a prime.
  -- The next line only stops the unused-variable warning, so that the compile output stays empty.
  have _ := hcl
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 61 * m - 1 := by omega
  have hm1 : 3 ≤ m := by omega
  have hm2 : m ≤ 7 := by omega
  interval_cases m <;> exact absurd hp (by norm_num)

theorem parent_127 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 127 ∣ l + 1 → 761 ≤ l := by
  intro l hl h127 hd
  -- hcl is not needed here: no candidate below the bound is a prime.
  -- The next line only stops the unused-variable warning, so that the compile output stays empty.
  have _ := hcl
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 127 * m - 1 := by omega
  have hm1 : 2 ≤ m := by omega
  have hm2 : m ≤ 5 := by omega
  interval_cases m <;> exact absurd hp (by norm_num)

def gpen (c : ℕ) : ℚ :=
  if c = 31 then 558 / 556 else if c = 43 then 258 / 256 else if c = 61 then 488 / 486
  else if c = 127 then 762 / 760 else 129 / 127

def bud (c : ℕ) : ℕ :=
  if c = 53 ∨ c = 107 then 3 else if c = 71 then 2 else if c = 11 ∨ c = 23 ∨ c = 47 then 1 else 0

theorem gpen_one_le (c : ℕ) : 1 ≤ gpen c := by
  unfold gpen
  split_ifs <;> norm_num

theorem bud_dvd (c : ℕ) (hc : c ∈ ({11, 23, 31, 43, 47, 53, 61, 71, 107, 127} : Finset ℕ)) : 3 ^ bud c ∣ c + 1 := by
  simp only [mem_insert, mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [bud]

/-- The part of the weight `(c + 1) / c * gpen c` that the budget does not pay for:
the weight is at most `g3_a c * (129 / 127) ^ bud c` (lemma `g3_w_le`). -/
def g3_a (c : ℕ) : ℚ :=
  if c = 11 then 12 / 11 else if c = 23 then 24 / 23 else if c = 47 then 48 / 47
  else if c = 31 then 144 / 139 else if c = 43 then 33 / 32 else if c = 61 then 248 / 243
  else if c = 127 then 96 / 95 else 1

lemma g3_a_one_le (c : ℕ) : 1 ≤ g3_a c := by
  unfold g3_a
  split_ifs <;> norm_num

/-- Equality holds for seven members; the inequality is strict for 53, 71 and 107. -/
lemma g3_w_le (c : ℕ) (hc : c ∈ ({11, 23, 31, 43, 47, 53, 61, 71, 107, 127} : Finset ℕ)) :
    ((c : ℚ) + 1) / c * gpen c ≤ g3_a c * (129 / 127) ^ bud c := by
  simp only [mem_insert, mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [gpen, bud, g3_a]

/-- The exact value of the product is `18284544 / 14274605`, about `1.280914`. -/
lemma g3_a_prod :
    ∏ c ∈ ({11, 23, 31, 43, 47, 53, 61, 71, 107, 127} : Finset ℕ), g3_a c ≤ 1281 / 1000 := by
  norm_num [g3_a]

theorem final_num (k p e : ℕ) (S : Finset ℕ)
    (hS : S ⊆ ({11, 23, 31, 43, 47, 53, 61, 71, 107, 127} : Finset ℕ))
    (hk3 : 3 ≤ k) (hk4 : k ≤ 4) (hp : 400 < p) (hb : (∑ c ∈ S, bud c) + e + 1 ≤ 2 * k) :
    (64 / 63 : ℚ) * (∏ c ∈ S, (((c : ℚ) + 1) / c * gpen c)) * (129 / 127) ^ e * ((2 : ℚ) ^ p + 1) * 8 ^ k
      < 9 ^ k * 2 ^ p := by
  have hx : (2 : ℚ) ^ 12 ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) (by omega)
  have hx1 : (0 : ℚ) ≤ 2 ^ p + 1 := by positivity
  -- each weight is at most `g3_a c * (129 / 127) ^ bud c`
  have h1 : ∏ c ∈ S, (((c : ℚ) + 1) / c * gpen c) ≤
      (∏ c ∈ S, g3_a c) * (129 / 127 : ℚ) ^ (∑ c ∈ S, bud c) := by
    rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    exact prod_le_prod (fun c _ => by have := gpen_one_le c; positivity)
      (fun c hc => g3_w_le c (hS hc))
  -- every `g3_a c` is at least 1, so the product over `S` is at most the product over all ten
  have h2 : ∏ c ∈ S, g3_a c ≤ 1281 / 1000 :=
    (prod_le_prod_of_subset_of_one_le hS (fun c _ => zero_le_one.trans (g3_a_one_le c))
      (fun c _ _ => g3_a_one_le c)).trans g3_a_prod
  -- an upper bound `n` for the spent budget bounds the exponent of `129 / 127`
  have h3 : ∀ n, (∑ c ∈ S, bud c) + e ≤ n →
      (∏ c ∈ S, (((c : ℚ) + 1) / c * gpen c)) * (129 / 127) ^ e ≤ 1281 / 1000 * (129 / 127) ^ n :=
    fun n hn =>
    calc (∏ c ∈ S, (((c : ℚ) + 1) / c * gpen c)) * (129 / 127) ^ e
        ≤ (∏ c ∈ S, g3_a c) * (129 / 127 : ℚ) ^ (∑ c ∈ S, bud c) * (129 / 127) ^ e :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (∏ c ∈ S, g3_a c) * (129 / 127 : ℚ) ^ ((∑ c ∈ S, bud c) + e) := by
          rw [mul_assoc, ← pow_add]
      _ ≤ 1281 / 1000 * (129 / 127) ^ n :=
          mul_le_mul h2 (pow_le_pow_right₀ (by norm_num) hn) (by positivity) (by norm_num)
  -- `k = 3` allows exponent 5, `k = 4` allows exponent 7; what is left is linear in `2 ^ p`
  interval_cases k
  · linarith [mul_le_mul_of_nonneg_right (h3 5 (by omega)) hx1]
  · linarith [mul_le_mul_of_nonneg_right (h3 7 (by omega)) hx1]

/-- Two odd primes: if `r ∣ p + 1` then `p + 1` is an even multiple of `r`, so `2 * r ≤ p + 1`. -/
lemma g4_tail_bound_two_mul_le {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hr : r.Prime) (hr3 : 3 < r)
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
lemma g4_tail_bound_edge {x y : ℚ} (hy : 3 < y) (h : 2 * y ≤ x + 1) :
    (x + 1) / (x - 1) ≤ y / (y - 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

/-- Leaf bound: the product of `(p + 1) / p` over `T` is at most the product of
`(p + 1) / (p - 1)` over the members of `T` that have no child in `T`. -/
theorem g4_tail_bound (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime ∧ 3 < p)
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
    have h2 := g4_tail_bound_two_mul_le (hp p (hUT p hpU)).1 (hp p (hUT p hpU)).2
      (hp _ (hfT p hpU)).1 (hp _ (hfT p hpU)).2 (hfd p hpU)
    exact g4_tail_bound_edge (h3 _ (hfT p hpU)) (by exact_mod_cast h2)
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
theorem g4_one_sub_sum_le_prod (s : Finset ℕ) (x : ℕ → ℚ) (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hxa := hx a (mem_insert_self a s)
    have hs : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ 1 := fun i hi => hx i (mem_insert_of_mem hi)
    have hS : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i hi => (hs i hi).1
    rw [prod_insert ha, sum_insert ha]
    linarith [mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr hxa.2), mul_nonneg hxa.1 hS]

/-- Distinct exponents, all at least 8: the sum of (1/2)^e is at most 1/128. -/
theorem g4_half_pow_sum_le (G : Finset ℕ) (hG : ∀ e ∈ G, 8 ≤ e) :
    ∑ e ∈ G, (1 / 2 : ℚ) ^ e ≤ 1 / 128 := by
  have hA : G ⊆ Ico 8 (G.sup id + 1) := fun e he =>
    mem_Ico.mpr ⟨hG e he, Nat.lt_succ_of_le (le_sup (f := id) he)⟩
  calc ∑ e ∈ G, (1 / 2 : ℚ) ^ e ≤ ∑ e ∈ Ico 8 (G.sup id + 1), (1 / 2 : ℚ) ^ e :=
        sum_le_sum_of_subset_of_nonneg hA (fun _ _ _ => by positivity)
    _ ≤ (1 / 2 : ℚ) ^ 8 / (1 - 1 / 2) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = 1 / 128 := by norm_num

/-- Distinct exponents, all at least 8: the product of 2^e / (2^e - 2) is at most 64/63. -/
theorem g4_mersenne_prod (G : Finset ℕ) (hG : ∀ e ∈ G, 8 ≤ e) :
    ∏ e ∈ G, ((2 : ℚ) ^ e / ((2 : ℚ) ^ e - 2)) ≤ 64 / 63 := by
  have h256 : ∀ e ∈ G, (256 : ℚ) ≤ 2 ^ e := fun e he => by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (hG e he)
    linarith
  have hx : ∀ e ∈ G, 0 ≤ 2 * (1 / 2 : ℚ) ^ e ∧ 2 * (1 / 2 : ℚ) ^ e ≤ 1 := fun e he => by
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℚ) ≤ 1 / 2) (by norm_num) (hG e he)
    exact ⟨by positivity, by linarith⟩
  have hQ := g4_one_sub_sum_le_prod G (fun e => 2 * (1 / 2 : ℚ) ^ e) hx
  rw [← mul_sum] at hQ
  have hS := g4_half_pow_sum_le G hG
  have hPQ : (∏ e ∈ G, ((2 : ℚ) ^ e / ((2 : ℚ) ^ e - 2))) *
      ∏ e ∈ G, (1 - 2 * (1 / 2 : ℚ) ^ e) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun e he => ?_
    have h1 : (2 : ℚ) ^ e - 2 ≠ 0 := by linarith [h256 e he]
    rw [one_div_pow]
    field_simp
  have hP0 : 0 ≤ ∏ e ∈ G, ((2 : ℚ) ^ e / ((2 : ℚ) ^ e - 2)) :=
    prod_nonneg fun e he => div_nonneg (by positivity) (by linarith [h256 e he])
  have hQ' : (63 / 64 : ℚ) ≤ ∏ e ∈ G, (1 - 2 * (1 / 2 : ℚ) ^ e) := by linarith
  linarith [mul_le_mul_of_nonneg_left hQ' hP0]

/-- If `l > 127` and 2 is the only prime factor of `l + 1`, then `l + 1 = 2 ^ e` with `e ≥ 8`. -/
theorem g4_pow_two_leaf (l : ℕ) (h127 : 127 < l)
    (h : ∀ s : ℕ, s.Prime → s ∣ l + 1 → s = 2) : ∃ e : ℕ, 8 ≤ e ∧ l + 1 = 2 ^ e := by
  have e := Nat.eq_prime_pow_of_unique_prime_dvd (n := l + 1) (p := 2) (by omega)
    (fun hs hd => h _ hs hd)
  refine ⟨_, ?_, e⟩
  by_contra hlt
  generalize (l + 1).primeFactorsList.length = k at e hlt
  have h2 : 2 ^ k ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- Mersenne leaves above 127: the product of `(l + 1) / (l - 1)` is at most 64/63. -/
theorem g4_mer_bound (M : Finset ℕ)
    (hM : ∀ l ∈ M, 127 < l ∧ ∀ s : ℕ, s.Prime → s ∣ l + 1 → s = 2) :
    ∏ l ∈ M, ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ 64 / 63 := by
  have hpow : ∀ l ∈ M, ∃ e : ℕ, 8 ≤ e ∧ l + 1 = 2 ^ e := fun l hl =>
    g4_pow_two_leaf l (hM l hl).1 (hM l hl).2
  choose! e he8 hee using hpow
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
    _ ≤ 64 / 63 := g4_mersenne_prod _ fun x hx => by
        obtain ⟨l, hl, rfl⟩ := mem_image.mp hx
        exact he8 l hl

/-- Leaves above 127: each factor `(l + 1) / (l - 1)` is at most 129/127. -/
theorem g4_car_bound (C : Finset ℕ) (hC : ∀ l ∈ C, 127 < l) :
    ∏ l ∈ C, ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ (129 / 127) ^ C.card := by
  have h128 : ∀ l ∈ C, (128 : ℚ) ≤ l := fun l hl => by
    have h := hC l hl
    exact_mod_cast (show 128 ≤ l by omega)
  rw [← prod_const]
  refine prod_le_prod (fun l hl => ?_) (fun l hl => ?_)
  · exact div_nonneg (by linarith [h128 l hl]) (by linarith [h128 l hl])
  · rw [div_le_div_iff₀ (by linarith [h128 l hl]) (by norm_num)]
    linarith [h128 l hl]

/-- Leaves with a child in `S`: charge each leaf to one child. Distinct leaves get distinct
children, so the product of `(l + 1) / (l - 1)` is at most the product of `g` over `S`. -/
theorem g4_sup_bound (P S : Finset ℕ) (g : ℕ → ℚ) (hg1 : ∀ c, 1 ≤ g c)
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

theorem leaf_product_bound (T : Finset ℕ) (hT : ∀ r ∈ T, r.Prime ∧ 3 < r)
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T)
    (uniq : ∀ r ∈ T, ∀ a ∈ T, ∀ b ∈ T, r ∣ a + 1 → r ∣ b + 1 → a = b)
    (g : ℕ → ℚ) (hg1 : ∀ c, 1 ≤ g c)
    (hg : ∀ c ∈ T, c ≤ 127 → ∀ l ∈ T, 127 < l → c ∣ l + 1 → ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ g c) :
    ∃ Car : Finset ℕ, Car ⊆ T ∧ (∀ l ∈ Car, 127 < l ∧ 3 ∣ l + 1) ∧
      (∏ r ∈ T, ((r : ℚ) + 1) / r) ≤
        (64 / 63) * (∏ c ∈ T.filter (fun c => c ≤ 127), (((c : ℚ) + 1) / c * g c)) * (129 / 127) ^ Car.card := by
  -- S: members up to 127, F: members above 127
  have hsplitT := prod_filter_mul_prod_filter_not T (fun c => c ≤ 127)
    (fun r : ℕ => ((r : ℚ) + 1) / r)
  set S := T.filter (fun c => c ≤ 127)
  set F := T.filter (fun c => ¬ c ≤ 127)
  have hS : ∀ c ∈ S, c ∈ T ∧ c ≤ 127 := fun c h => mem_filter.mp h
  have hF : ∀ l ∈ F, l ∈ T ∧ 127 < l := fun l h =>
    ⟨(mem_filter.mp h).1, not_le.mp (mem_filter.mp h).2⟩
  -- step 1: leaf bound on F
  have hW := g4_tail_bound F (fun p hp => hT p (hF p hp).1)
    (fun r hr p hp q hq => uniq r (hF r hr).1 p (hF p hp).1 q (hF q hq).1)
  set LF := F.filter (fun l => ∀ r ∈ F, ¬ r ∣ l + 1)
  have hLF : ∀ l ∈ LF, l ∈ F ∧ ∀ r ∈ F, ¬ r ∣ l + 1 := fun l h => mem_filter.mp h
  have hLT : ∀ l ∈ LF, l ∈ T ∧ 127 < l := fun l h => hF l (hLF l h).1
  -- step 2: split the leaves of F into Sup, Car, Mer
  have hsplit1 := prod_filter_mul_prod_filter_not LF (fun l => ∃ c ∈ S, c ∣ l + 1)
    (fun l : ℕ => ((l : ℚ) + 1) / ((l : ℚ) - 1))
  set Sup := LF.filter (fun l => ∃ c ∈ S, c ∣ l + 1)
  set Rest := LF.filter (fun l => ¬ ∃ c ∈ S, c ∣ l + 1)
  have hSup : ∀ l ∈ Sup, l ∈ LF ∧ ∃ c ∈ S, c ∣ l + 1 := fun l h => mem_filter.mp h
  have hRest : ∀ l ∈ Rest, l ∈ LF ∧ ¬ ∃ c ∈ S, c ∣ l + 1 := fun l h => mem_filter.mp h
  have hsplit2 := prod_filter_mul_prod_filter_not Rest (fun l => 3 ∣ l + 1)
    (fun l : ℕ => ((l : ℚ) + 1) / ((l : ℚ) - 1))
  set Car := Rest.filter (fun l => 3 ∣ l + 1)
  set Mer := Rest.filter (fun l => ¬ 3 ∣ l + 1)
  have hCar : ∀ l ∈ Car, l ∈ Rest ∧ 3 ∣ l + 1 := fun l h => mem_filter.mp h
  have hMer : ∀ l ∈ Mer, l ∈ Rest ∧ ¬ 3 ∣ l + 1 := fun l h => mem_filter.mp h
  -- step 3: Mer
  have hmer : ∏ l ∈ Mer, ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ 64 / 63 := by
    refine g4_mer_bound Mer fun l hl => ?_
    have hlR := hRest l (hMer l hl).1
    have hlT := hLT l hlR.1
    refine ⟨hlT.2, fun s hs hd => ?_⟩
    by_contra hs2
    have hs3 : s ≠ 3 := fun h => (hMer l hl).2 (h ▸ hd)
    have hs4 : 3 < s := by
      have := hs.two_le
      omega
    have hsT : s ∈ T := hcl l hlT.1 s hs hs4 hd
    by_cases h127 : s ≤ 127
    · exact hlR.2 ⟨s, mem_filter.mpr ⟨hsT, h127⟩, hd⟩
    · exact (hLF l hlR.1).2 s (mem_filter.mpr ⟨hsT, h127⟩) hd
  -- step 4: Car
  have hcar : ∏ l ∈ Car, ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ (129 / 127) ^ Car.card :=
    g4_car_bound Car fun l hl => (hLT l (hRest l (hCar l hl).1).1).2
  -- step 5: Sup
  have hsup : ∏ l ∈ Sup, ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ ∏ c ∈ S, g c := by
    refine g4_sup_bound Sup S g hg1 (fun l hl => ?_) (fun l hl => ?_) (fun c hc a ha b hb => ?_)
    · have := (hLT l (hSup l hl).1).2
      omega
    · obtain ⟨c, hc, hd⟩ := (hSup l hl).2
      have hl' := hLT l (hSup l hl).1
      exact ⟨c, hc, hd, hg c (hS c hc).1 (hS c hc).2 l hl'.1 hl'.2 hd⟩
    · exact uniq c (hS c hc).1 a (hLT a (hSup a ha).1).1 b (hLT b (hSup b hb).1).1
  -- step 6: combine
  have hC0 : ∀ l ∈ LF, (0 : ℚ) ≤ ((l : ℚ) + 1) / ((l : ℚ) - 1) := fun l hl => by
    have h : (127 : ℚ) < l := by exact_mod_cast (hLT l hl).2
    exact div_nonneg (by linarith) (by linarith)
  have hmer0 : (0 : ℚ) ≤ ∏ l ∈ Mer, ((l : ℚ) + 1) / ((l : ℚ) - 1) :=
    prod_nonneg fun l hl => hC0 l (hRest l (hMer l hl).1).1
  have hrest0 : (0 : ℚ) ≤ ∏ l ∈ Rest, ((l : ℚ) + 1) / ((l : ℚ) - 1) :=
    prod_nonneg fun l hl => hC0 l (hRest l hl).1
  have hG0 : (0 : ℚ) ≤ ∏ c ∈ S, g c := prod_nonneg fun c _ => zero_le_one.trans (hg1 c)
  have hA0 : (0 : ℚ) ≤ ∏ c ∈ S, ((c : ℚ) + 1) / c := prod_nonneg fun c _ => by positivity
  have hrest : ∏ l ∈ Rest, ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤
      (129 / 127) ^ Car.card * (64 / 63) := by
    rw [← hsplit2]
    exact mul_le_mul hcar hmer hmer0 (by positivity)
  have hleaf : ∏ l ∈ LF, ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤
      (∏ c ∈ S, g c) * ((129 / 127) ^ Car.card * (64 / 63)) := by
    rw [← hsplit1]
    exact mul_le_mul hsup hrest hrest0 hG0
  refine ⟨Car, fun l hl => (hLT l (hRest l (hCar l hl).1).1).1,
    fun l hl => ⟨(hLT l (hRest l (hCar l hl).1).1).2, (hCar l hl).2⟩, ?_⟩
  rw [← hsplitT]
  calc (∏ c ∈ S, ((c : ℚ) + 1) / c) * ∏ r ∈ F, ((r : ℚ) + 1) / r
      ≤ (∏ c ∈ S, ((c : ℚ) + 1) / c) *
          ((∏ c ∈ S, g c) * ((129 / 127) ^ Car.card * (64 / 63))) :=
        mul_le_mul_of_nonneg_left (hW.trans hleaf) hA0
    _ = 64 / 63 * (∏ c ∈ S, (((c : ℚ) + 1) / c * g c)) * (129 / 127) ^ Car.card := by
        rw [prod_mul_distrib]
        ring

end OMA.K5

namespace OMA.K4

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
theorem small_members4 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T)
    (h11 : 11 ∉ T) :
    ∀ r ∈ T, r ≤ 127 → r ∈ ({5, 19, 23, 29, 31, 37, 47, 53, 59, 61, 71, 73, 79, 89, 107, 113, 127} : Finset ℕ) := by
  -- primes excluded by hT
  have n7 : 7 ∉ T := fun h => (hT 7 h).2.2 (by simp)
  have n17 : 17 ∉ T := fun h => (hT 17 h).2.2 (by simp)
  have n67 : 67 ∉ T := fun h => (hT 67 h).2.2 (by simp)
  have n83 : 83 ∉ T := fun h => (hT 83 h).2.2 (by simp)
  -- primes excluded by closure: a prime above 3 dividing r + 1 would be a member
  have n13 : 13 ∉ T := fun h => n7 (hcl 13 h 7 (by norm_num) (by norm_num) (by norm_num))
  have n41 : 41 ∉ T := fun h => n7 (hcl 41 h 7 (by norm_num) (by norm_num) (by norm_num))
  have n43 : 43 ∉ T := fun h => h11 (hcl 43 h 11 (by norm_num) (by norm_num) (by norm_num))
  have n97 : 97 ∉ T := fun h => n7 (hcl 97 h 7 (by norm_num) (by norm_num) (by norm_num))
  have n101 : 101 ∉ T := fun h => n17 (hcl 101 h 17 (by norm_num) (by norm_num) (by norm_num))
  have n103 : 103 ∉ T := fun h => n13 (hcl 103 h 13 (by norm_num) (by norm_num) (by norm_num))
  have n109 : 109 ∉ T := fun h => h11 (hcl 109 h 11 (by norm_num) (by norm_num) (by norm_num))
  intro r hr hle
  have hp := (hT r hr).1
  have h3 := (hT r hr).2.1
  -- 124 cases: excluded prime, or not a prime, or one of the seventeen listed values
  interval_cases r <;> first | contradiction | (norm_num at hp; done) | simp

-- The seventeen ncparent4 lemmas share one pattern: write l + 1 = c * m, assume l is below the
-- bound, and go through the short range of m. Each case ends in one of three ways:
-- 3 ∣ l + 1 (omega), l is not a prime (norm_num), or closure puts 7 or 11 in T.
-- For c = 19, 53, 79 the range of m has at most one value and no case split is needed.

theorem ncparent4_5 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T)
    (h11 : 11 ∉ T) :
    ∀ l ∈ T, 127 < l → 5 ∣ l + 1 → ¬ 3 ∣ l + 1 → 199 ≤ l := by
  intro l hl h127 hd h3
  have _ := h11
  have n7 : 7 ∉ T := fun h => (hT 7 h).2.2 (by simp)
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 5 * m - 1 := by omega
  have hm1 : 26 ≤ m := by omega
  have hm2 : m ≤ 39 := by omega
  -- m = 28 gives the prime 139, and 140 = 7 * 20 puts 7 in T
  interval_cases m <;>
    first
    | omega
    | (norm_num at hp; done)
    | exact n7 (hcl _ hl 7 (by norm_num) (by norm_num) (by omega))

theorem ncparent4_19 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T)
    (h11 : 11 ∉ T) :
    ∀ l ∈ T, 127 < l → 19 ∣ l + 1 → ¬ 3 ∣ l + 1 → 151 ≤ l := by
  intro l hl h127 hd h3
  have _ := hcl -- not needed: the only candidate below the bound is not a prime
  have _ := h11
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  -- 128 < 19 * m ≤ 151 forces m = 7, and l = 132 is not a prime
  obtain rfl : l = 132 := by omega
  norm_num at hp

theorem ncparent4_23 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T)
    (h11 : 11 ∉ T) :
    ∀ l ∈ T, 127 < l → 23 ∣ l + 1 → ¬ 3 ∣ l + 1 → 229 ≤ l := by
  intro l hl h127 hd h3
  have _ := hcl -- not needed: no candidate below the bound is a prime
  have _ := h11
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 23 * m - 1 := by omega
  have hm1 : 6 ≤ m := by omega
  have hm2 : m ≤ 9 := by omega
  interval_cases m <;> first | omega | exact absurd hp (by norm_num)

theorem ncparent4_29 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T)
    (h11 : 11 ∉ T) :
    ∀ l ∈ T, 127 < l → 29 ∣ l + 1 → ¬ 3 ∣ l + 1 → 463 ≤ l := by
  intro l hl h127 hd h3
  have _ := hcl -- not needed: no candidate below the bound is a prime
  have _ := h11
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 29 * m - 1 := by omega
  have hm1 : 5 ≤ m := by omega
  have hm2 : m ≤ 15 := by omega
  interval_cases m <;> first | omega | exact absurd hp (by norm_num)

theorem ncparent4_31 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T)
    (h11 : 11 ∉ T) :
    ∀ l ∈ T, 127 < l → 31 ∣ l + 1 → ¬ 3 ∣ l + 1 → 619 ≤ l := by
  intro l hl h127 hd h3
  have _ := h11
  have n7 : 7 ∉ T := fun h => (hT 7 h).2.2 (by simp)
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 31 * m - 1 := by omega
  have hm1 : 5 ≤ m := by omega
  have hm2 : m ≤ 19 := by omega
  -- m = 14 gives the prime 433, and 434 = 7 * 62 puts 7 in T
  interval_cases m <;>
    first
    | omega
    | (norm_num at hp; done)
    | exact n7 (hcl _ hl 7 (by norm_num) (by norm_num) (by omega))

theorem ncparent4_37 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T)
    (h11 : 11 ∉ T) :
    ∀ l ∈ T, 127 < l → 37 ∣ l + 1 → ¬ 3 ∣ l + 1 → 739 ≤ l := by
  intro l hl h127 hd h3
  have _ := hcl -- not needed: no candidate below the bound is a prime
  have _ := h11
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 37 * m - 1 := by omega
  have hm1 : 4 ≤ m := by omega
  have hm2 : m ≤ 19 := by omega
  interval_cases m <;> first | omega | exact absurd hp (by norm_num)

theorem ncparent4_47 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T)
    (h11 : 11 ∉ T) :
    ∀ l ∈ T, 127 < l → 47 ∣ l + 1 → ¬ 3 ∣ l + 1 → 751 ≤ l := by
  intro l hl h127 hd h3
  have _ := hcl -- not needed: no candidate below the bound is a prime
  have _ := h11
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 47 * m - 1 := by omega
  have hm1 : 3 ≤ m := by omega
  have hm2 : m ≤ 15 := by omega
  interval_cases m <;> first | omega | exact absurd hp (by norm_num)

theorem ncparent4_53 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T)
    (h11 : 11 ∉ T) :
    ∀ l ∈ T, 127 < l → 53 ∣ l + 1 → ¬ 3 ∣ l + 1 → 211 ≤ l := by
  intro l hl h127 hd h3
  have _ := hT -- not needed
  have _ := hcl
  have _ := h11
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  -- 128 < 53 * m ≤ 211 forces m = 3, and then 3 ∣ l + 1 = 159
  omega

theorem ncparent4_59 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T)
    (h11 : 11 ∉ T) :
    ∀ l ∈ T, 127 < l → 59 ∣ l + 1 → ¬ 3 ∣ l + 1 → 2713 ≤ l := by
  intro l hl h127 hd h3
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 59 * m - 1 := by omega
  have hm1 : 3 ≤ m := by omega
  have hm2 : m ≤ 45 := by omega
  -- m = 22 gives the prime 1297, and 1298 = 11 * 118 puts 11 in T
  interval_cases m <;>
    first
    | omega
    | (norm_num at hp; done)
    | exact h11 (hcl _ hl 11 (by norm_num) (by norm_num) (by omega))

theorem ncparent4_61 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T)
    (h11 : 11 ∉ T) :
    ∀ l ∈ T, 127 < l → 61 ∣ l + 1 → ¬ 3 ∣ l + 1 → 487 ≤ l := by
  intro l hl h127 hd h3
  have _ := hcl -- not needed: no candidate below the bound is a prime
  have _ := h11
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 61 * m - 1 := by omega
  have hm1 : 3 ≤ m := by omega
  have hm2 : m ≤ 7 := by omega
  interval_cases m <;> first | omega | exact absurd hp (by norm_num)

theorem ncparent4_71 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T)
    (h11 : 11 ∉ T) :
    ∀ l ∈ T, 127 < l → 71 ∣ l + 1 → ¬ 3 ∣ l + 1 → 283 ≤ l := by
  intro l hl h127 hd h3
  have _ := hcl -- not needed: no candidate below the bound is a prime
  have _ := h11
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 71 * m - 1 := by omega
  have hm1 : 2 ≤ m := by omega
  have hm2 : m ≤ 3 := by omega
  interval_cases m <;> first | omega | exact absurd hp (by norm_num)

theorem ncparent4_73 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T)
    (h11 : 11 ∉ T) :
    ∀ l ∈ T, 127 < l → 73 ∣ l + 1 → ¬ 3 ∣ l + 1 → 1459 ≤ l := by
  intro l hl h127 hd h3
  have _ := h11
  have n7 : 7 ∉ T := fun h => (hT 7 h).2.2 (by simp)
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 73 * m - 1 := by omega
  have hm1 : 2 ≤ m := by omega
  have hm2 : m ≤ 19 := by omega
  -- m = 14 gives the prime 1021, and 1022 = 7 * 146 puts 7 in T
  interval_cases m <;>
    first
    | omega
    | (norm_num at hp; done)
    | exact n7 (hcl _ hl 7 (by norm_num) (by norm_num) (by omega))

theorem ncparent4_79 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T)
    (h11 : 11 ∉ T) :
    ∀ l ∈ T, 127 < l → 79 ∣ l + 1 → ¬ 3 ∣ l + 1 → 157 ≤ l := by
  intro l hl h127 hd h3
  have _ := hT -- not needed
  have _ := hcl
  have _ := h11
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  -- 128 < 79 * m ≤ 157 has no solution
  omega

theorem ncparent4_89 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T)
    (h11 : 11 ∉ T) :
    ∀ l ∈ T, 127 < l → 89 ∣ l + 1 → ¬ 3 ∣ l + 1 → 1423 ≤ l := by
  intro l hl h127 hd h3
  have _ := hcl -- not needed: no candidate below the bound is a prime
  have _ := h11
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 89 * m - 1 := by omega
  have hm1 : 2 ≤ m := by omega
  have hm2 : m ≤ 15 := by omega
  interval_cases m <;> first | omega | exact absurd hp (by norm_num)

theorem ncparent4_107 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T)
    (h11 : 11 ∉ T) :
    ∀ l ∈ T, 127 < l → 107 ∣ l + 1 → ¬ 3 ∣ l + 1 → 1069 ≤ l := by
  intro l hl h127 hd h3
  have _ := hcl -- not needed: no candidate below the bound is a prime
  have _ := h11
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 107 * m - 1 := by omega
  have hm1 : 2 ≤ m := by omega
  have hm2 : m ≤ 9 := by omega
  interval_cases m <;> first | omega | exact absurd hp (by norm_num)

theorem ncparent4_113 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T)
    (h11 : 11 ∉ T) :
    ∀ l ∈ T, 127 < l → 113 ∣ l + 1 → ¬ 3 ∣ l + 1 → 1129 ≤ l := by
  intro l hl h127 hd h3
  have _ := hcl -- not needed: no candidate below the bound is a prime
  have _ := h11
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 113 * m - 1 := by omega
  have hm1 : 2 ≤ m := by omega
  have hm2 : m ≤ 9 := by omega
  interval_cases m <;> first | omega | exact absurd hp (by norm_num)

theorem ncparent4_127 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T)
    (h11 : 11 ∉ T) :
    ∀ l ∈ T, 127 < l → 127 ∣ l + 1 → ¬ 3 ∣ l + 1 → 2539 ≤ l := by
  intro l hl h127 hd h3
  have _ := h11
  have n7 : 7 ∉ T := fun h => (hT 7 h).2.2 (by simp)
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 127 * m - 1 := by omega
  have hm1 : 2 ≤ m := by omega
  have hm2 : m ≤ 19 := by omega
  -- m = 14 gives the prime 1777, and 1778 = 7 * 254 puts 7 in T
  interval_cases m <;>
    first
    | omega
    | (norm_num at hp; done)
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

def pen4 (S : Finset ℕ) (c : ℕ) : ℚ :=
  if c = 5 then (if 19 ∈ S ∨ 29 ∈ S ∨ 59 ∈ S ∨ 79 ∈ S ∨ 89 ∈ S then 1 else 200 / 198)
  else if c = 19 then (if 37 ∈ S ∨ 113 ∈ S then 1 else 152 / 150)
  else if c = 23 then 230 / 228
  else if c = 29 then 464 / 462
  else if c = 31 then (if 61 ∈ S then 1 else 620 / 618)
  else if c = 37 then (if 73 ∈ S then 1 else 740 / 738)
  else if c = 47 then 752 / 750
  else if c = 53 then 212 / 210
  else if c = 59 then 2714 / 2712
  else if c = 61 then 488 / 486
  else if c = 71 then 284 / 282
  else if c = 73 then 1460 / 1458
  else if c = 79 then 158 / 156
  else if c = 89 then 1424 / 1422
  else if c = 107 then 1070 / 1068
  else if c = 113 then 1130 / 1128
  else if c = 127 then 2540 / 2538
  else 1

def bud4 (c : ℕ) : ℕ :=
  if c = 53 ∨ c = 107 then 3 else if c = 71 ∨ c = 89 then 2
  else if c = 5 ∨ c = 23 ∨ c = 29 ∨ c = 47 ∨ c = 59 ∨ c = 113 then 1 else 0

/-- An if-then-else of two rationals that are at least 1 is at least 1. -/
lemma e3_ite (q : Prop) [Decidable q] (x y : ℚ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    1 ≤ if q then x else y := by
  split_ifs <;> assumption

theorem pen4_one_le (S : Finset ℕ) (c : ℕ) : 1 ≤ pen4 S c := by
  have n1 : (1 : ℚ) ≤ 1 := le_refl 1
  unfold pen4
  -- one application per branch of the definition; a blind split of the seventeen nested
  -- conditions is far too slow
  exact e3_ite _ _ _ (e3_ite _ _ _ n1 (by norm_num)) <|
    e3_ite _ _ _ (e3_ite _ _ _ n1 (by norm_num)) <|
    e3_ite _ _ _ (by norm_num) <|
    e3_ite _ _ _ (by norm_num) <|
    e3_ite _ _ _ (e3_ite _ _ _ n1 (by norm_num)) <|
    e3_ite _ _ _ (e3_ite _ _ _ n1 (by norm_num)) <|
    e3_ite _ _ _ (by norm_num) <|
    e3_ite _ _ _ (by norm_num) <|
    e3_ite _ _ _ (by norm_num) <|
    e3_ite _ _ _ (by norm_num) <|
    e3_ite _ _ _ (by norm_num) <|
    e3_ite _ _ _ (by norm_num) <|
    e3_ite _ _ _ (by norm_num) <|
    e3_ite _ _ _ (by norm_num) <|
    e3_ite _ _ _ (by norm_num) <|
    e3_ite _ _ _ (by norm_num) <|
    e3_ite _ _ _ (by norm_num) n1

theorem bud4_dvd (c : ℕ) (hc : c ∈ ({5, 19, 23, 29, 31, 37, 47, 53, 59, 61, 71, 73, 79, 89, 107, 113, 127} : Finset ℕ)) : 3 ^ bud4 c ∣ c + 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> norm_num [bud4]

/-- A product over a subset `S` of the seventeen-element set is a product of seventeen factors,
one for each possible member. -/
lemma e3_prod_expand (S : Finset ℕ)
    (hS : S ⊆ ({5, 19, 23, 29, 31, 37, 47, 53, 59, 61, 71, 73, 79, 89, 107, 113, 127} : Finset ℕ))
    (f : ℕ → ℚ) :
    ∏ c ∈ S, f c = (if 5 ∈ S then f 5 else 1) * ((if 19 ∈ S then f 19 else 1) *
      ((if 23 ∈ S then f 23 else 1) * ((if 29 ∈ S then f 29 else 1) *
      ((if 31 ∈ S then f 31 else 1) * ((if 37 ∈ S then f 37 else 1) *
      ((if 47 ∈ S then f 47 else 1) * ((if 53 ∈ S then f 53 else 1) *
      ((if 59 ∈ S then f 59 else 1) * ((if 61 ∈ S then f 61 else 1) *
      ((if 71 ∈ S then f 71 else 1) * ((if 73 ∈ S then f 73 else 1) *
      ((if 79 ∈ S then f 79 else 1) * ((if 89 ∈ S then f 89 else 1) *
      ((if 107 ∈ S then f 107 else 1) * ((if 113 ∈ S then f 113 else 1) *
      (if 127 ∈ S then f 127 else 1)))))))))))))))) := by
  have h : ∏ c ∈ S, f c =
      ∏ c ∈ ({5, 19, 23, 29, 31, 37, 47, 53, 59, 61, 71, 73, 79, 89, 107, 113, 127} : Finset ℕ),
        if c ∈ S then f c else 1 := by
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hS]
  rw [h, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
    Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp),
    Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp),
    Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp),
    Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp),
    Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton]

/-- The same for a sum. -/
lemma e3_sum_expand (S : Finset ℕ)
    (hS : S ⊆ ({5, 19, 23, 29, 31, 37, 47, 53, 59, 61, 71, 73, 79, 89, 107, 113, 127} : Finset ℕ))
    (f : ℕ → ℕ) :
    ∑ c ∈ S, f c = (if 5 ∈ S then f 5 else 0) + ((if 19 ∈ S then f 19 else 0) +
      ((if 23 ∈ S then f 23 else 0) + ((if 29 ∈ S then f 29 else 0) +
      ((if 31 ∈ S then f 31 else 0) + ((if 37 ∈ S then f 37 else 0) +
      ((if 47 ∈ S then f 47 else 0) + ((if 53 ∈ S then f 53 else 0) +
      ((if 59 ∈ S then f 59 else 0) + ((if 61 ∈ S then f 61 else 0) +
      ((if 71 ∈ S then f 71 else 0) + ((if 73 ∈ S then f 73 else 0) +
      ((if 79 ∈ S then f 79 else 0) + ((if 89 ∈ S then f 89 else 0) +
      ((if 107 ∈ S then f 107 else 0) + ((if 113 ∈ S then f 113 else 0) +
      (if 127 ∈ S then f 127 else 0)))))))))))))))) := by
  have h : ∑ c ∈ S, f c =
      ∑ c ∈ ({5, 19, 23, 29, 31, 37, 47, 53, 59, 61, 71, 73, 79, 89, 107, 113, 127} : Finset ℕ),
        if c ∈ S then f c else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS]
  rw [h, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]

lemma e3_pen4_5 (S : Finset ℕ) :
    pen4 S 5 = if 19 ∈ S ∨ 29 ∈ S ∨ 59 ∈ S ∨ 79 ∈ S ∨ 89 ∈ S then 1 else 200 / 198 := by
  simp [pen4]
lemma e3_pen4_19 (S : Finset ℕ) : pen4 S 19 = if 37 ∈ S ∨ 113 ∈ S then 1 else 152 / 150 := by
  simp [pen4]
lemma e3_pen4_23 (S : Finset ℕ) : pen4 S 23 = 230 / 228 := by simp [pen4]
lemma e3_pen4_29 (S : Finset ℕ) : pen4 S 29 = 464 / 462 := by simp [pen4]
lemma e3_pen4_31 (S : Finset ℕ) : pen4 S 31 = if 61 ∈ S then 1 else 620 / 618 := by simp [pen4]
lemma e3_pen4_37 (S : Finset ℕ) : pen4 S 37 = if 73 ∈ S then 1 else 740 / 738 := by simp [pen4]
lemma e3_pen4_47 (S : Finset ℕ) : pen4 S 47 = 752 / 750 := by simp [pen4]
lemma e3_pen4_53 (S : Finset ℕ) : pen4 S 53 = 212 / 210 := by simp [pen4]
lemma e3_pen4_59 (S : Finset ℕ) : pen4 S 59 = 2714 / 2712 := by simp [pen4]
lemma e3_pen4_61 (S : Finset ℕ) : pen4 S 61 = 488 / 486 := by simp [pen4]
lemma e3_pen4_71 (S : Finset ℕ) : pen4 S 71 = 284 / 282 := by simp [pen4]
lemma e3_pen4_73 (S : Finset ℕ) : pen4 S 73 = 1460 / 1458 := by simp [pen4]
lemma e3_pen4_79 (S : Finset ℕ) : pen4 S 79 = 158 / 156 := by simp [pen4]
lemma e3_pen4_89 (S : Finset ℕ) : pen4 S 89 = 1424 / 1422 := by simp [pen4]
lemma e3_pen4_107 (S : Finset ℕ) : pen4 S 107 = 1070 / 1068 := by simp [pen4]
lemma e3_pen4_113 (S : Finset ℕ) : pen4 S 113 = 1130 / 1128 := by simp [pen4]
lemma e3_pen4_127 (S : Finset ℕ) : pen4 S 127 = 2540 / 2538 := by simp [pen4]

lemma e3_bud4_vals : bud4 5 = 1 ∧ bud4 19 = 0 ∧ bud4 23 = 1 ∧ bud4 29 = 1 ∧ bud4 31 = 0 ∧
    bud4 37 = 0 ∧ bud4 47 = 1 ∧ bud4 53 = 3 ∧ bud4 59 = 1 ∧ bud4 61 = 0 ∧ bud4 71 = 2 ∧
    bud4 73 = 0 ∧ bud4 79 = 0 ∧ bud4 89 = 2 ∧ bud4 107 = 3 ∧ bud4 113 = 1 ∧ bud4 127 = 0 := by
  simp [bud4]

/-- Group A: the members 31, 61 and 127 cost no budget and do not interact with the rest.
The largest value `327680 / 308367` (about `1.06263`) is reached when all three are present. -/
lemma e3_groupA (a31 a61 a127 : Prop) [Decidable a31] [Decidable a61] [Decidable a127] :
    (if a31 then ((31 : ℚ) + 1) / 31 * (if a61 then 1 else 620 / 618) else 1) *
      (if a61 then ((61 : ℚ) + 1) / 61 * (488 / 486) else 1) *
      (if a127 then ((127 : ℚ) + 1) / 127 * (2540 / 2538) else 1) ≤ 1063 / 1000 := by
  by_cases h31 : a31 <;> by_cases h61 : a61 <;> by_cases h127 : a127 <;>
    simp only [h31, h61, h127, if_true, if_false] <;> norm_num

/-- Group B: the carriers 23, 47, 53, 71, 107 (budgets 1, 1, 3, 2, 3) against `132 / 130` per
budget unit. The largest ratio `21632 / 20691` (about `1.04548`) is reached at 23 and 47. -/
lemma e3_groupB (a23 a47 a53 a71 a107 : Prop) [Decidable a23] [Decidable a47] [Decidable a53]
    [Decidable a71] [Decidable a107] :
    (if a23 then ((23 : ℚ) + 1) / 23 * (230 / 228) else 1) *
      (if a47 then ((47 : ℚ) + 1) / 47 * (752 / 750) else 1) *
      (if a53 then ((53 : ℚ) + 1) / 53 * (212 / 210) else 1) *
      (if a71 then ((71 : ℚ) + 1) / 71 * (284 / 282) else 1) *
      (if a107 then ((107 : ℚ) + 1) / 107 * (1070 / 1068) else 1) ≤
    523 / 500 * (132 / 130) ^ (((if a23 then 1 else 0) + (if a47 then 1 else 0) +
      (if a53 then 3 else 0) + (if a71 then 2 else 0) + (if a107 then 3 else 0) : ℕ)) := by
  by_cases h23 : a23 <;> by_cases h47 : a47 <;> by_cases h53 : a53 <;> by_cases h71 : a71 <;>
    by_cases h107 : a107 <;> simp only [h23, h47, h53, h71, h107, if_true, if_false] <;> norm_num

/-- At most one of five propositions holds: six cases. -/
lemma e3_six (a b c d e : Prop) (hab : ¬ (a ∧ b)) (hac : ¬ (a ∧ c)) (had : ¬ (a ∧ d))
    (hae : ¬ (a ∧ e)) (hbc : ¬ (b ∧ c)) (hbd : ¬ (b ∧ d)) (hbe : ¬ (b ∧ e)) (hcd : ¬ (c ∧ d))
    (hce : ¬ (c ∧ e)) (hde : ¬ (d ∧ e)) :
    (¬ a ∧ ¬ b ∧ ¬ c ∧ ¬ d ∧ ¬ e) ∨ (a ∧ ¬ b ∧ ¬ c ∧ ¬ d ∧ ¬ e) ∨ (¬ a ∧ b ∧ ¬ c ∧ ¬ d ∧ ¬ e) ∨
      (¬ a ∧ ¬ b ∧ c ∧ ¬ d ∧ ¬ e) ∨ (¬ a ∧ ¬ b ∧ ¬ c ∧ d ∧ ¬ e) ∨ (¬ a ∧ ¬ b ∧ ¬ c ∧ ¬ d ∧ e) := by
  by_cases ha : a
  · exact Or.inr (Or.inl ⟨ha, fun hb => hab ⟨ha, hb⟩, fun hc => hac ⟨ha, hc⟩,
      fun hd => had ⟨ha, hd⟩, fun he => hae ⟨ha, he⟩⟩)
  by_cases hb : b
  · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, fun hc => hbc ⟨hb, hc⟩, fun hd => hbd ⟨hb, hd⟩,
      fun he => hbe ⟨hb, he⟩⟩))
  by_cases hc : c
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb, hc, fun hd => hcd ⟨hc, hd⟩,
      fun he => hce ⟨hc, he⟩⟩)))
  by_cases hd : d
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb, hc, hd, fun he => hde ⟨hd, he⟩⟩))))
  by_cases he : e
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hb, hc, hd, he⟩))))
  · exact Or.inl ⟨ha, hb, hc, hd, he⟩

/-- Not both of two propositions hold: three cases. -/
lemma e3_three (a b : Prop) (hab : ¬ (a ∧ b)) : (¬ a ∧ ¬ b) ∨ (a ∧ ¬ b) ∨ (¬ a ∧ b) := by
  tauto

/-- Group F, the family of 5 (5 itself is present): at most one of 19, 29, 59, 79, 89, not both
of 37 and 113, and 73; that is 36 cases. Budgets 29, 59, 113 cost 1 and 89 costs 2. The largest
ratio `320 / 243` (about `1.31687`) is reached at 19, 37, 73. -/
lemma e3_groupF (a19 a29 a37 a59 a73 a79 a89 a113 : Prop) [Decidable a19] [Decidable a29]
    [Decidable a37] [Decidable a59] [Decidable a73] [Decidable a79] [Decidable a89]
    [Decidable a113]
    (h1 : ¬ (a19 ∧ a29)) (h2 : ¬ (a19 ∧ a59)) (h3 : ¬ (a19 ∧ a79)) (h4 : ¬ (a19 ∧ a89))
    (h5 : ¬ (a29 ∧ a59)) (h6 : ¬ (a29 ∧ a79)) (h7 : ¬ (a29 ∧ a89)) (h8 : ¬ (a59 ∧ a79))
    (h9 : ¬ (a59 ∧ a89)) (h10 : ¬ (a79 ∧ a89)) (h11 : ¬ (a37 ∧ a113)) :
    ((5 : ℚ) + 1) / 5 * (if a19 ∨ a29 ∨ a59 ∨ a79 ∨ a89 then 1 else 200 / 198) *
      (if a19 then ((19 : ℚ) + 1) / 19 * (if a37 ∨ a113 then 1 else 152 / 150) else 1) *
      (if a29 then ((29 : ℚ) + 1) / 29 * (464 / 462) else 1) *
      (if a37 then ((37 : ℚ) + 1) / 37 * (if a73 then 1 else 740 / 738) else 1) *
      (if a59 then ((59 : ℚ) + 1) / 59 * (2714 / 2712) else 1) *
      (if a73 then ((73 : ℚ) + 1) / 73 * (1460 / 1458) else 1) *
      (if a79 then ((79 : ℚ) + 1) / 79 * (158 / 156) else 1) *
      (if a89 then ((89 : ℚ) + 1) / 89 * (1424 / 1422) else 1) *
      (if a113 then ((113 : ℚ) + 1) / 113 * (1130 / 1128) else 1) ≤
    1317 / 1000 * (132 / 130) ^ (((if a29 then 1 else 0) + (if a59 then 1 else 0) +
      (if a89 then 2 else 0) + (if a113 then 1 else 0) : ℕ)) := by
  rcases e3_six a19 a29 a59 a79 a89 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 with
    ⟨g19, g29, g59, g79, g89⟩ | ⟨g19, g29, g59, g79, g89⟩ | ⟨g19, g29, g59, g79, g89⟩ |
    ⟨g19, g29, g59, g79, g89⟩ | ⟨g19, g29, g59, g79, g89⟩ | ⟨g19, g29, g59, g79, g89⟩ <;>
  rcases e3_three a37 a113 h11 with ⟨g37, g113⟩ | ⟨g37, g113⟩ | ⟨g37, g113⟩ <;>
  by_cases g73 : a73 <;>
  simp only [g19, g29, g59, g79, g89, g37, g113, g73, if_true, if_false, or_self, or_true,
    or_false] <;>
  norm_num

/-- The three group bounds multiply, and the budget turns into at most five powers of
`132 / 130`. -/
lemma e3_combine (x5 x19 x23 x29 x31 x37 x47 x53 x59 x61 x71 x73 x79 x89 x107 x113 x127 : ℚ)
    (bB bF m : ℕ)
    (hA : x31 * x61 * x127 ≤ 1063 / 1000)
    (hB0 : 0 ≤ x23 * x47 * x53 * x71 * x107)
    (hB : x23 * x47 * x53 * x71 * x107 ≤ 523 / 500 * (132 / 130) ^ bB)
    (hF0 : 0 ≤ x5 * x19 * x29 * x37 * x59 * x73 * x79 * x89 * x113)
    (hF : x5 * x19 * x29 * x37 * x59 * x73 * x79 * x89 * x113 ≤ 1317 / 1000 * (132 / 130) ^ bF)
    (hb : bB + bF + m ≤ 5) :
    x5 * (x19 * (x23 * (x29 * (x31 * (x37 * (x47 * (x53 * (x59 * (x61 * (x71 * (x73 * (x79 *
      (x89 * (x107 * (x113 * x127))))))))))))))) * (132 / 130) ^ m ≤ 159 / 100 := by
  have hr : (132 / 130 : ℚ) ^ (bB + bF + m) ≤ (132 / 130) ^ 5 :=
    pow_le_pow_right₀ (by norm_num) hb
  have hm : (0 : ℚ) ≤ (132 / 130) ^ m := by positivity
  have h1 : x31 * x61 * x127 * (x23 * x47 * x53 * x71 * x107) *
      (x5 * x19 * x29 * x37 * x59 * x73 * x79 * x89 * x113) ≤
      1063 / 1000 * (523 / 500 * (132 / 130) ^ bB) * (1317 / 1000 * (132 / 130) ^ bF) :=
    mul_le_mul (mul_le_mul hA hB hB0 (by norm_num)) hF hF0 (by positivity)
  calc x5 * (x19 * (x23 * (x29 * (x31 * (x37 * (x47 * (x53 * (x59 * (x61 * (x71 * (x73 * (x79 *
        (x89 * (x107 * (x113 * x127))))))))))))))) * (132 / 130) ^ m
      = x31 * x61 * x127 * (x23 * x47 * x53 * x71 * x107) *
        (x5 * x19 * x29 * x37 * x59 * x73 * x79 * x89 * x113) * (132 / 130) ^ m := by ring
    _ ≤ 1063 / 1000 * (523 / 500 * (132 / 130) ^ bB) * (1317 / 1000 * (132 / 130) ^ bF) *
        (132 / 130) ^ m := mul_le_mul_of_nonneg_right h1 hm
    _ = 1063 / 1000 * (523 / 500) * (1317 / 1000) * (132 / 130) ^ (bB + bF + m) := by
        rw [pow_add, pow_add]; ring
    _ ≤ 1063 / 1000 * (523 / 500) * (1317 / 1000) * (132 / 130) ^ 5 :=
        mul_le_mul_of_nonneg_left hr (by norm_num)
    _ ≤ 159 / 100 := by norm_num

/-- The product of the weights times the free units is at most `159 / 100`
(the exact maximum is about `1.579043`). -/
lemma e3_key (S : Finset ℕ)
    (hS : S ⊆ ({5, 19, 23, 29, 31, 37, 47, 53, 59, 61, 71, 73, 79, 89, 107, 113, 127} : Finset ℕ))
    (h5 : 5 ∈ S)
    (hpar5 : ∀ a ∈ ({19, 29, 59, 79, 89} : Finset ℕ), ∀ b ∈ ({19, 29, 59, 79, 89} : Finset ℕ),
      a ∈ S → b ∈ S → a = b)
    (hpar19 : ¬ (37 ∈ S ∧ 113 ∈ S)) (m : ℕ) (hb : (∑ c ∈ S, bud4 c) + m ≤ 6) :
    (∏ c ∈ S, (((c : ℚ) + 1) / c * pen4 S c)) * (132 / 130) ^ m ≤ 159 / 100 := by
  have g1 : ¬ (19 ∈ S ∧ 29 ∈ S) := fun h =>
    absurd (hpar5 19 (by simp) 29 (by simp) h.1 h.2) (by norm_num)
  have g2 : ¬ (19 ∈ S ∧ 59 ∈ S) := fun h =>
    absurd (hpar5 19 (by simp) 59 (by simp) h.1 h.2) (by norm_num)
  have g3 : ¬ (19 ∈ S ∧ 79 ∈ S) := fun h =>
    absurd (hpar5 19 (by simp) 79 (by simp) h.1 h.2) (by norm_num)
  have g4 : ¬ (19 ∈ S ∧ 89 ∈ S) := fun h =>
    absurd (hpar5 19 (by simp) 89 (by simp) h.1 h.2) (by norm_num)
  have g5 : ¬ (29 ∈ S ∧ 59 ∈ S) := fun h =>
    absurd (hpar5 29 (by simp) 59 (by simp) h.1 h.2) (by norm_num)
  have g6 : ¬ (29 ∈ S ∧ 79 ∈ S) := fun h =>
    absurd (hpar5 29 (by simp) 79 (by simp) h.1 h.2) (by norm_num)
  have g7 : ¬ (29 ∈ S ∧ 89 ∈ S) := fun h =>
    absurd (hpar5 29 (by simp) 89 (by simp) h.1 h.2) (by norm_num)
  have g8 : ¬ (59 ∈ S ∧ 79 ∈ S) := fun h =>
    absurd (hpar5 59 (by simp) 79 (by simp) h.1 h.2) (by norm_num)
  have g9 : ¬ (59 ∈ S ∧ 89 ∈ S) := fun h =>
    absurd (hpar5 59 (by simp) 89 (by simp) h.1 h.2) (by norm_num)
  have g10 : ¬ (79 ∈ S ∧ 89 ∈ S) := fun h =>
    absurd (hpar5 79 (by simp) 89 (by simp) h.1 h.2) (by norm_num)
  rw [e3_sum_expand S hS] at hb
  rw [e3_prod_expand S hS]
  simp only [e3_bud4_vals, h5, if_true] at hb
  simp only [e3_pen4_5, e3_pen4_19, e3_pen4_23, e3_pen4_29, e3_pen4_31, e3_pen4_37, e3_pen4_47,
    e3_pen4_53, e3_pen4_59, e3_pen4_61, e3_pen4_71, e3_pen4_73, e3_pen4_79, e3_pen4_89,
    e3_pen4_107, e3_pen4_113, e3_pen4_127, Nat.cast_ofNat, h5, if_true]
  exact e3_combine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m
    (e3_groupA (31 ∈ S) (61 ∈ S) (127 ∈ S)) (by positivity)
    (e3_groupB (23 ∈ S) (47 ∈ S) (53 ∈ S) (71 ∈ S) (107 ∈ S)) (by positivity)
    (e3_groupF (19 ∈ S) (29 ∈ S) (37 ∈ S) (59 ∈ S) (73 ∈ S) (79 ∈ S) (89 ∈ S) (113 ∈ S)
      g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 hpar19) (by omega)

theorem final_num4 (p m : ℕ) (S : Finset ℕ)
    (hS : S ⊆ ({5, 19, 23, 29, 31, 37, 47, 53, 59, 61, 71, 73, 79, 89, 107, 113, 127} : Finset ℕ))
    (h5 : 5 ∈ S)
    (hpar5 : ∀ a ∈ ({19, 29, 59, 79, 89} : Finset ℕ), ∀ b ∈ ({19, 29, 59, 79, 89} : Finset ℕ),
      a ∈ S → b ∈ S → a = b)
    (hpar19 : ¬ (37 ∈ S ∧ 113 ∈ S))
    (hp : 400 < p) (hb : (∑ c ∈ S, bud4 c) + m ≤ 6) :
    (2048 / 2047 : ℚ) * (804 / 802) * (∏ c ∈ S, (((c : ℚ) + 1) / c * pen4 S c)) * (132 / 130) ^ m
        * ((2 : ℚ) ^ p + 1) * 8 ^ 4 < 9 ^ 4 * 2 ^ p := by
  have hx : (2 : ℚ) ^ 12 ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) (by omega)
  have hx1 : (0 : ℚ) ≤ 2 ^ p + 1 := by positivity
  linarith [mul_le_mul_of_nonneg_right (e3_key S hS h5 hpar5 hpar19 m hb) hx1]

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

end OMA.K4

/-- For `k = 3, 4` every solution contains 5. -/
theorem OMA.K5.five_forced : ∀ p : ℕ, p.Prime → 400 < p → p%3 = 2 →
    ∀ k : ℕ, 3 ≤ k → k ≤ 4 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*k)*9^k*(∏ r ∈ T, r) → 5 ∈ T := by
  intro p hp h400 _ k hk3 hk4 T hT E
  by_contra h5
  have hT' : ∀ r ∈ T, r.Prime ∧ 3 < r := fun r hr => ⟨(hT r hr).1, (hT r hr).2.1⟩
  -- step 1: T is closed under prime divisors above 3 of r + 1, and parents are unique
  have hcl := OMA.K5.closure hT' E
  have uniq := OMA.K5.uniq_parent hT' E
  -- step 2: the members up to 127 lie in the ten-element set
  have hSU := OMA.K5.small_members T hT hcl h5
  -- step 3: a member l > 127 with the child c has (l + 1) / (l - 1) ≤ gpen c
  have hg : ∀ c ∈ T, c ≤ 127 → ∀ l ∈ T, 127 < l → c ∣ l + 1 →
      ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ OMA.K5.gpen c := by
    intro c hc hc127 l hl hl127 hd
    -- x ↦ (x + 1) / (x - 1) is decreasing for x > 1
    have key : ∀ L : ℕ, 1 < L → L ≤ l →
        ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ ((L : ℚ) + 1) / ((L : ℚ) - 1) := by
      intro L hL hLl
      have h1 : (1 : ℚ) < L := by exact_mod_cast hL
      have h2 : (L : ℚ) ≤ l := by exact_mod_cast hLl
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have h128 : 128 ≤ l := hl127
    have hc10 := hSU c hc hc127
    simp only [mem_insert, mem_singleton] at hc10
    rcases hc10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (key 128 (by norm_num) h128).trans (by norm_num [OMA.K5.gpen])
    · exact (key 128 (by norm_num) h128).trans (by norm_num [OMA.K5.gpen])
    · exact (key 557 (by norm_num) (OMA.K5.parent_31 T hT hcl l hl hl127 hd)).trans
        (by norm_num [OMA.K5.gpen])
    · exact (key 257 (by norm_num) (OMA.K5.parent_43 T hT hcl l hl hl127 hd)).trans
        (by norm_num [OMA.K5.gpen])
    · exact (key 128 (by norm_num) h128).trans (by norm_num [OMA.K5.gpen])
    · exact (key 128 (by norm_num) h128).trans (by norm_num [OMA.K5.gpen])
    · exact (key 487 (by norm_num) (OMA.K5.parent_61 T hT hcl l hl hl127 hd)).trans
        (by norm_num [OMA.K5.gpen])
    · exact (key 128 (by norm_num) h128).trans (by norm_num [OMA.K5.gpen])
    · exact (key 128 (by norm_num) h128).trans (by norm_num [OMA.K5.gpen])
    · exact (key 761 (by norm_num) (OMA.K5.parent_127 T hT hcl l hl hl127 hd)).trans
        (by norm_num [OMA.K5.gpen])
  -- step 4: the leaf bound, with the set Car of leaves that carry a factor 3
  obtain ⟨Car, hCarT, hCar, hW⟩ :=
    OMA.K5.leaf_product_bound T hT' hcl uniq OMA.K5.gpen OMA.K5.gpen_one_le hg
  set S := T.filter (fun c => c ≤ 127)
  have hS : S ⊆ ({11, 23, 31, 43, 47, 53, 61, 71, 107, 127} : Finset ℕ) := fun c hc =>
    hSU c (mem_filter.mp hc).1 (mem_filter.mp hc).2
  -- step 5: the 3-adic budget over S ∪ Car
  have hdisj : Disjoint S Car := disjoint_left.mpr fun c hcS hcC => by
    have h1 := (mem_filter.mp hcS).2
    have h2 := (hCar c hcC).1
    omega
  have hbud := OMA.K5.three_budget hT' (hp.odd_of_ne_two (by omega)) E (S ∪ Car)
    (union_subset (filter_subset _ _) hCarT) (fun c => if c ≤ 127 then OMA.K5.bud c else 1)
    (fun c hc => by
      rcases mem_union.mp hc with h | h
      · simp only [if_pos (mem_filter.mp h).2]
        exact OMA.K5.bud_dvd c (hS h)
      · simp only [if_neg (not_le.mpr (hCar c h).1), pow_one]
        exact (hCar c h).2)
  have e1 : ∑ c ∈ S, (if c ≤ 127 then OMA.K5.bud c else 1) = ∑ c ∈ S, OMA.K5.bud c :=
    sum_congr rfl fun c hc => if_pos (mem_filter.mp hc).2
  have e2 : ∑ c ∈ Car, (if c ≤ 127 then OMA.K5.bud c else 1) = Car.card := by
    rw [card_eq_sum_ones]
    exact sum_congr rfl fun c hc => if_neg (not_le.mpr (hCar c hc).1)
  rw [sum_union hdisj, e1, e2] at hbud
  -- step 6: the weight identity contradicts the numeric inequality
  have hweq := OMA.K5.weight_eq hT' (by omega : 3 * k ≤ p) E
  have hfin := OMA.K5.final_num k p Car.card S hS hk3 hk4 h400 hbud
  have hpos : (0 : ℚ) ≤ ((2 : ℚ) ^ p + 1) * 8 ^ k := by positivity
  have hmul := mul_le_mul_of_nonneg_right hW hpos
  linarith

/-- For `k = 4` a solution that contains 5 also contains 11. -/
theorem OMA.K4.eleven_forced : ∀ p : ℕ, p.Prime → 400 < p → p%3 = 2 → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T, r) → 5 ∈ T → 11 ∈ T := by
  intro p hp h400 h3 T hT E h5
  by_contra h11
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
  have hcl := OMA.K4.closure hT' E
  have uniq := OMA.K4.uniq_parent hT' E
  obtain ⟨q0, hq0T, hq0, hq03⟩ := OMA.K4.root_carrier hT' hp h400 h3 E
  -- step 2: q0 uses one unit of the 3-adic budget 2 * 4 - 1, so every set without q0 has 6 left
  have budget : ∀ C : Finset ℕ, C ⊆ T → q0 ∉ C → ∀ b : ℕ → ℕ, (∀ c ∈ C, 3 ^ b c ∣ c + 1) →
      (∑ c ∈ C, b c) ≤ 6 := by
    intro C hC hq0C b hb
    have h := OMA.K4.three_budget (k := 4) hT' hodd E (insert q0 C) (insert_subset hq0T hC)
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
  -- step 3: the members up to 127 lie in the seventeen-element set, and 5 is one of them
  have hSU := OMA.K4.small_members4 T hT hcl h11
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℕ, S = T.filter (fun c => c ≤ 127) := ⟨_, rfl⟩
  have hSmem : ∀ c, c ∈ S → c ∈ T ∧ c ≤ 127 := fun c hc => by
    rw [hSdef] at hc
    exact mem_filter.mp hc
  have hS : S ⊆
      ({5, 19, 23, 29, 31, 37, 47, 53, 59, 61, 71, 73, 79, 89, 107, 113, 127} : Finset ℕ) :=
    fun c hc => hSU c (hSmem c hc).1 (hSmem c hc).2
  have h5S : 5 ∈ S := by
    rw [hSdef]
    exact mem_filter.mpr ⟨h5, by norm_num⟩
  -- step 4: a member has one parent. Two members of {19, 29, 59, 79, 89} are both parents of 5,
  -- and 37, 113 are both parents of 19 (which is a member as soon as 37 is one).
  have hd5 : ∀ a ∈ ({19, 29, 59, 79, 89} : Finset ℕ), 5 ∣ a + 1 := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hpar5 : ∀ a ∈ ({19, 29, 59, 79, 89} : Finset ℕ),
      ∀ b ∈ ({19, 29, 59, 79, 89} : Finset ℕ), a ∈ S → b ∈ S → a = b :=
    fun a ha b hb haS hbS =>
      uniq 5 h5 a (hSmem a haS).1 b (hSmem b hbS).1 (hd5 a ha) (hd5 b hb)
  have hpar19 : ¬ (37 ∈ S ∧ 113 ∈ S) := fun h => by
    have h37 := (hSmem 37 h.1).1
    have h113 := (hSmem 113 h.2).1
    have h19 : 19 ∈ T := hcl 37 h37 19 (by norm_num) (by norm_num) (by norm_num)
    have e := uniq 19 h19 37 h37 113 h113 (by norm_num) (by norm_num)
    omega
  -- a member x up to 127 with c ∣ x + 1 is the only parent of c, so c has no parent above 127
  have par : ∀ c ∈ T, ∀ x ∈ S, c ∣ x + 1 → ∀ l ∈ T, 127 < l → c ∣ l + 1 → False := by
    intro c hc x hx hcx l hl hl127 hd
    have h1 := uniq c hc x (hSmem x hx).1 l hl hcx hd
    have h2 := (hSmem x hx).2
    omega
  -- step 5: a member l > 127 with the child c and 3 ∤ l + 1 has (l + 1) / (l - 1) ≤ pen4 S c
  have hg : ∀ c ∈ T, c ≤ 127 → ∀ l ∈ T, 127 < l → c ∣ l + 1 → ¬ 3 ∣ l + 1 →
      ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ OMA.K4.pen4 S c := by
    intro c hc hc127 l hl hl127 hd hn3
    have hc17 := hSU c hc hc127
    simp only [mem_insert, mem_singleton] at hc17
    rcases hc17 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · by_cases hx : 19 ∈ S ∨ 29 ∈ S ∨ 59 ∈ S ∨ 79 ∈ S ∨ 89 ∈ S
      · rcases hx with hx | hx | hx | hx | hx
        · exact (par 5 hc 19 hx (by norm_num) l hl hl127 hd).elim
        · exact (par 5 hc 29 hx (by norm_num) l hl hl127 hd).elim
        · exact (par 5 hc 59 hx (by norm_num) l hl hl127 hd).elim
        · exact (par 5 hc 79 hx (by norm_num) l hl hl127 hd).elim
        · exact (par 5 hc 89 hx (by norm_num) l hl hl127 hd).elim
      · refine (key l 199 (by norm_num)
          (OMA.K4.ncparent4_5 T hT hcl h11 l hl hl127 hd hn3)).trans ?_
        rw [OMA.K4.e3_pen4_5, if_neg hx]
        norm_num
    · by_cases hx : 37 ∈ S ∨ 113 ∈ S
      · rcases hx with hx | hx
        · exact (par 19 hc 37 hx (by norm_num) l hl hl127 hd).elim
        · exact (par 19 hc 113 hx (by norm_num) l hl hl127 hd).elim
      · refine (key l 151 (by norm_num)
          (OMA.K4.ncparent4_19 T hT hcl h11 l hl hl127 hd hn3)).trans ?_
        rw [OMA.K4.e3_pen4_19, if_neg hx]
        norm_num
    · refine (key l 229 (by norm_num)
        (OMA.K4.ncparent4_23 T hT hcl h11 l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4.e3_pen4_23]
      norm_num
    · refine (key l 463 (by norm_num)
        (OMA.K4.ncparent4_29 T hT hcl h11 l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4.e3_pen4_29]
      norm_num
    · by_cases hx : 61 ∈ S
      · exact (par 31 hc 61 hx (by norm_num) l hl hl127 hd).elim
      · refine (key l 619 (by norm_num)
          (OMA.K4.ncparent4_31 T hT hcl h11 l hl hl127 hd hn3)).trans ?_
        rw [OMA.K4.e3_pen4_31, if_neg hx]
        norm_num
    · by_cases hx : 73 ∈ S
      · exact (par 37 hc 73 hx (by norm_num) l hl hl127 hd).elim
      · refine (key l 739 (by norm_num)
          (OMA.K4.ncparent4_37 T hT hcl h11 l hl hl127 hd hn3)).trans ?_
        rw [OMA.K4.e3_pen4_37, if_neg hx]
        norm_num
    · refine (key l 751 (by norm_num)
        (OMA.K4.ncparent4_47 T hT hcl h11 l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4.e3_pen4_47]
      norm_num
    · refine (key l 211 (by norm_num)
        (OMA.K4.ncparent4_53 T hT hcl h11 l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4.e3_pen4_53]
      norm_num
    · refine (key l 2713 (by norm_num)
        (OMA.K4.ncparent4_59 T hT hcl h11 l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4.e3_pen4_59]
      norm_num
    · refine (key l 487 (by norm_num)
        (OMA.K4.ncparent4_61 T hT hcl h11 l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4.e3_pen4_61]
      norm_num
    · refine (key l 283 (by norm_num)
        (OMA.K4.ncparent4_71 T hT hcl h11 l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4.e3_pen4_71]
      norm_num
    · refine (key l 1459 (by norm_num)
        (OMA.K4.ncparent4_73 T hT hcl h11 l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4.e3_pen4_73]
      norm_num
    · refine (key l 157 (by norm_num)
        (OMA.K4.ncparent4_79 T hT hcl h11 l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4.e3_pen4_79]
      norm_num
    · refine (key l 1423 (by norm_num)
        (OMA.K4.ncparent4_89 T hT hcl h11 l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4.e3_pen4_89]
      norm_num
    · refine (key l 1069 (by norm_num)
        (OMA.K4.ncparent4_107 T hT hcl h11 l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4.e3_pen4_107]
      norm_num
    · refine (key l 1129 (by norm_num)
        (OMA.K4.ncparent4_113 T hT hcl h11 l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4.e3_pen4_113]
      norm_num
    · refine (key l 2539 (by norm_num)
        (OMA.K4.ncparent4_127 T hT hcl h11 l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4.e3_pen4_127]
      norm_num
  -- step 6: the leaf bound, with the set Car of leaves above 127 that carry a factor 3
  have hmer : ∀ l ∈ T, 127 < l → ∀ g : ℕ, l + 1 = 2 ^ g → 13 ≤ g := fun l hl h127 g hlg =>
    OMA.K4.mersenne_exp13 l g (hT l hl).1 h127 hlg
  obtain ⟨Car, hCarT, hCar, hW⟩ :=
    OMA.K4.leaf_product_bound2 T hT' hcl uniq hmer (OMA.K4.pen4 S) (OMA.K4.pen4_one_le S) hg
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
            exact (key l 131 (by norm_num) (OMA.K4.carrier_ge_131 l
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
    (fun c => if c ≤ 127 then OMA.K4.bud4 c else 1)
    (fun c hc => by
      rcases mem_union.mp hc with h | h
      · simp only [if_pos (hSmem c h).2]
        exact OMA.K4.bud4_dvd c (hS h)
      · have hc' := hCar c (mem_of_mem_erase h)
        simp only [if_neg (not_le.mpr hc'.1), pow_one]
        exact hc'.2)
  have e1 : ∑ c ∈ S, (if c ≤ 127 then OMA.K4.bud4 c else 1) = ∑ c ∈ S, OMA.K4.bud4 c :=
    sum_congr rfl fun c hc => if_pos (hSmem c hc).2
  have e2 : ∑ c ∈ Car.erase q0, (if c ≤ 127 then OMA.K4.bud4 c else 1) = (Car.erase q0).card := by
    rw [card_eq_sum_ones]
    exact sum_congr rfl fun c hc => if_neg (not_le.mpr (hCar c (mem_of_mem_erase hc)).1)
  rw [sum_union hdisj, e1, e2] at hbud
  -- step 9: the weight identity contradicts the numeric inequality
  have hweq := OMA.K4.weight_eq (k := 4) hT' (by omega) E
  have hfin := OMA.K4.final_num4 p (Car.erase q0).card S hS h5S hpar5 hpar19 h400 hbud
  have hP0 : (0 : ℚ) ≤ 2048 / 2047 * ∏ c ∈ S, (((c : ℚ) + 1) / c * OMA.K4.pen4 S c) :=
    mul_nonneg (by norm_num) (prod_nonneg fun c _ =>
      mul_nonneg (by positivity) (zero_le_one.trans (OMA.K4.pen4_one_le S c)))
  have hpos : (0 : ℚ) ≤ ((2 : ℚ) ^ p + 1) * 8 ^ 4 := by positivity
  have hmul := mul_le_mul_of_nonneg_right (hW.trans (mul_le_mul_of_nonneg_left hcar hP0)) hpos
  linarith

namespace OMA.K4b

theorem small_members4b (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ r ∈ T, r ≤ 127 → r ∈ ({5, 11, 19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 71, 73, 79, 89, 107, 109, 113, 127} : Finset ℕ) := by
  have n7 : 7 ∉ T := fun h => (hT 7 h).2.2 (by simp)
  have n17 : 17 ∉ T := fun h => (hT 17 h).2.2 (by simp)
  have n67 : 67 ∉ T := fun h => (hT 67 h).2.2 (by simp)
  have n83 : 83 ∉ T := fun h => (hT 83 h).2.2 (by simp)
  have n13 : 13 ∉ T := fun h => n7 (hcl 13 h 7 (by norm_num) (by norm_num) (by norm_num))
  have n41 : 41 ∉ T := fun h => n7 (hcl 41 h 7 (by norm_num) (by norm_num) (by norm_num))
  have n97 : 97 ∉ T := fun h => n7 (hcl 97 h 7 (by norm_num) (by norm_num) (by norm_num))
  have n101 : 101 ∉ T := fun h => n17 (hcl 101 h 17 (by norm_num) (by norm_num) (by norm_num))
  have n103 : 103 ∉ T := fun h => n13 (hcl 103 h 13 (by norm_num) (by norm_num) (by norm_num))
  intro r hr hle
  have hp := (hT r hr).1
  have h3 := (hT r hr).2.1
  -- contradiction: an excluded prime, or hp says a composite number is prime; decide: listed value
  interval_cases r <;> first | contradiction | decide

theorem ncparent4b_5 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 5 ∣ l + 1 → ¬ 3 ∣ l + 1 → 199 ≤ l := by
  intro l hl h127 hd h3
  have n7 : 7 ∉ T := fun h => (hT 7 h).2.2 (by simp)
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 5 * m - 1 := by omega
  have hm1 : 26 ≤ m := by omega
  have hm2 : m ≤ 39 := by omega
  interval_cases m <;> first | omega | exact n7 (hcl _ hl 7 (by norm_num) (by norm_num) (by omega)) | exact absurd hp (by norm_num)

theorem ncparent4b_11 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 11 ∣ l + 1 → ¬ 3 ∣ l + 1 → 241 ≤ l := by
  intro l hl h127 hd h3
  have _ := hcl
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 11 * m - 1 := by omega
  have hm1 : 12 ≤ m := by omega
  have hm2 : m ≤ 21 := by omega
  interval_cases m <;> first | omega | exact absurd hp (by norm_num)

theorem ncparent4b_19 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 19 ∣ l + 1 → ¬ 3 ∣ l + 1 → 151 ≤ l := by
  intro l hl h127 hd h3
  have _ := hcl
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 19 * m - 1 := by omega
  have hm1 : 7 ≤ m := by omega
  have hm2 : m ≤ 7 := by omega
  interval_cases m; exact absurd hp (by norm_num)

theorem ncparent4b_23 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 23 ∣ l + 1 → ¬ 3 ∣ l + 1 → 229 ≤ l := by
  intro l hl h127 hd h3
  have _ := hcl
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 23 * m - 1 := by omega
  have hm1 : 6 ≤ m := by omega
  have hm2 : m ≤ 9 := by omega
  interval_cases m <;> first | omega | exact absurd hp (by norm_num)

theorem ncparent4b_29 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 29 ∣ l + 1 → ¬ 3 ∣ l + 1 → 463 ≤ l := by
  intro l hl h127 hd h3
  have _ := hcl
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 29 * m - 1 := by omega
  have hm1 : 5 ≤ m := by omega
  have hm2 : m ≤ 15 := by omega
  interval_cases m <;> first | omega | exact absurd hp (by norm_num)

theorem ncparent4b_31 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 31 ∣ l + 1 → ¬ 3 ∣ l + 1 → 619 ≤ l := by
  intro l hl h127 hd h3
  have n7 : 7 ∉ T := fun h => (hT 7 h).2.2 (by simp)
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 31 * m - 1 := by omega
  have hm1 : 5 ≤ m := by omega
  have hm2 : m ≤ 19 := by omega
  interval_cases m <;> first | omega | exact n7 (hcl _ hl 7 (by norm_num) (by norm_num) (by omega)) | exact absurd hp (by norm_num)

theorem ncparent4b_37 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 37 ∣ l + 1 → ¬ 3 ∣ l + 1 → 739 ≤ l := by
  intro l hl h127 hd h3
  have _ := hcl
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 37 * m - 1 := by omega
  have hm1 : 4 ≤ m := by omega
  have hm2 : m ≤ 19 := by omega
  interval_cases m <;> first | omega | exact absurd hp (by norm_num)

theorem ncparent4b_43 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 43 ∣ l + 1 → ¬ 3 ∣ l + 1 → 859 ≤ l := by
  intro l hl h127 hd h3
  have n7 : 7 ∉ T := fun h => (hT 7 h).2.2 (by simp)
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 43 * m - 1 := by omega
  have hm1 : 3 ≤ m := by omega
  have hm2 : m ≤ 19 := by omega
  interval_cases m <;> first | omega | exact n7 (hcl _ hl 7 (by norm_num) (by norm_num) (by omega)) | exact absurd hp (by norm_num)

theorem ncparent4b_47 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 47 ∣ l + 1 → ¬ 3 ∣ l + 1 → 751 ≤ l := by
  intro l hl h127 hd h3
  have _ := hcl
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 47 * m - 1 := by omega
  have hm1 : 3 ≤ m := by omega
  have hm2 : m ≤ 15 := by omega
  interval_cases m <;> first | omega | exact absurd hp (by norm_num)

theorem ncparent4b_53 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 53 ∣ l + 1 → ¬ 3 ∣ l + 1 → 211 ≤ l := by
  intro l hl h127 hd h3
  have _ := hcl
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 53 * m - 1 := by omega
  have hm1 : 3 ≤ m := by omega
  have hm2 : m ≤ 3 := by omega
  interval_cases m; omega

theorem ncparent4b_59 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 59 ∣ l + 1 → ¬ 3 ∣ l + 1 → 1297 ≤ l := by
  intro l hl h127 hd h3
  have _ := hcl
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 59 * m - 1 := by omega
  have hm1 : 3 ≤ m := by omega
  have hm2 : m ≤ 21 := by omega
  interval_cases m <;> first | omega | exact absurd hp (by norm_num)

theorem ncparent4b_61 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 61 ∣ l + 1 → ¬ 3 ∣ l + 1 → 487 ≤ l := by
  intro l hl h127 hd h3
  have _ := hcl
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 61 * m - 1 := by omega
  have hm1 : 3 ≤ m := by omega
  have hm2 : m ≤ 7 := by omega
  interval_cases m <;> first | omega | exact absurd hp (by norm_num)

theorem ncparent4b_71 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 71 ∣ l + 1 → ¬ 3 ∣ l + 1 → 283 ≤ l := by
  intro l hl h127 hd h3
  have _ := hcl
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 71 * m - 1 := by omega
  have hm1 : 2 ≤ m := by omega
  have hm2 : m ≤ 3 := by omega
  interval_cases m <;> first | omega | exact absurd hp (by norm_num)

theorem ncparent4b_73 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 73 ∣ l + 1 → ¬ 3 ∣ l + 1 → 1459 ≤ l := by
  intro l hl h127 hd h3
  have n7 : 7 ∉ T := fun h => (hT 7 h).2.2 (by simp)
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 73 * m - 1 := by omega
  have hm1 : 2 ≤ m := by omega
  have hm2 : m ≤ 19 := by omega
  interval_cases m <;> first | omega | exact n7 (hcl _ hl 7 (by norm_num) (by norm_num) (by omega)) | exact absurd hp (by norm_num)

theorem ncparent4b_79 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 79 ∣ l + 1 → ¬ 3 ∣ l + 1 → 157 ≤ l := by
  intro l hl h127 hd h3
  have _ := hcl
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  omega

theorem ncparent4b_89 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 89 ∣ l + 1 → ¬ 3 ∣ l + 1 → 1423 ≤ l := by
  intro l hl h127 hd h3
  have _ := hcl
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 89 * m - 1 := by omega
  have hm1 : 2 ≤ m := by omega
  have hm2 : m ≤ 15 := by omega
  interval_cases m <;> first | omega | exact absurd hp (by norm_num)

theorem ncparent4b_107 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 107 ∣ l + 1 → ¬ 3 ∣ l + 1 → 1069 ≤ l := by
  intro l hl h127 hd h3
  have _ := hcl
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 107 * m - 1 := by omega
  have hm1 : 2 ≤ m := by omega
  have hm2 : m ≤ 9 := by omega
  interval_cases m <;> first | omega | exact absurd hp (by norm_num)

theorem ncparent4b_109 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 109 ∣ l + 1 → ¬ 3 ∣ l + 1 → 2179 ≤ l := by
  intro l hl h127 hd h3
  have _ := hcl
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 109 * m - 1 := by omega
  have hm1 : 2 ≤ m := by omega
  have hm2 : m ≤ 19 := by omega
  interval_cases m <;> first | omega | exact absurd hp (by norm_num)

theorem ncparent4b_113 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 113 ∣ l + 1 → ¬ 3 ∣ l + 1 → 1129 ≤ l := by
  intro l hl h127 hd h3
  have _ := hcl
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 113 * m - 1 := by omega
  have hm1 : 2 ≤ m := by omega
  have hm2 : m ≤ 9 := by omega
  interval_cases m <;> first | omega | exact absurd hp (by norm_num)

theorem ncparent4b_127 (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (hcl : ∀ r ∈ T, ∀ s : ℕ, s.Prime → 3 < s → s ∣ r + 1 → s ∈ T) :
    ∀ l ∈ T, 127 < l → 127 ∣ l + 1 → ¬ 3 ∣ l + 1 → 2539 ≤ l := by
  intro l hl h127 hd h3
  have n7 : 7 ∉ T := fun h => (hT 7 h).2.2 (by simp)
  have hp := (hT l hl).1
  by_contra hlt
  obtain ⟨m, hm⟩ := hd
  obtain rfl : l = 127 * m - 1 := by omega
  have hm1 : 2 ≤ m := by omega
  have hm2 : m ≤ 19 := by omega
  interval_cases m <;> first | omega | exact n7 (hcl _ hl 7 (by norm_num) (by norm_num) (by omega)) | exact absurd hp (by norm_num)

def pen4b (S : Finset ℕ) (c : ℕ) : ℚ :=
  if c = 5 then (if 19 ∈ S ∨ 29 ∈ S ∨ 59 ∈ S ∨ 79 ∈ S ∨ 89 ∈ S ∨ 109 ∈ S then 1 else 200 / 198)
  else if c = 11 then (if 43 ∈ S ∨ 109 ∈ S then 1 else 242 / 240)
  else if c = 19 then (if 37 ∈ S ∨ 113 ∈ S then 1 else 152 / 150)
  else if c = 23 then 230 / 228
  else if c = 29 then 464 / 462
  else if c = 31 then (if 61 ∈ S then 1 else 620 / 618)
  else if c = 37 then (if 73 ∈ S then 1 else 740 / 738)
  else if c = 43 then 860 / 858
  else if c = 47 then 752 / 750
  else if c = 53 then 212 / 210
  else if c = 59 then 1298 / 1296
  else if c = 61 then 488 / 486
  else if c = 71 then 284 / 282
  else if c = 73 then 1460 / 1458
  else if c = 79 then 158 / 156
  else if c = 89 then 1424 / 1422
  else if c = 107 then 1070 / 1068
  else if c = 109 then 2180 / 2178
  else if c = 113 then 1130 / 1128
  else if c = 127 then 2540 / 2538
  else 1

def bud4b (c : ℕ) : ℕ :=
  if c = 53 ∨ c = 107 then 3 else if c = 71 ∨ c = 89 then 2
  else if c = 5 ∨ c = 11 ∨ c = 23 ∨ c = 29 ∨ c = 47 ∨ c = 59 ∨ c = 113 then 1 else 0

/-- An if-then-else of two rationals that are at least 1 is at least 1. -/
lemma g2_ite (q : Prop) [Decidable q] (x y : ℚ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    1 ≤ if q then x else y := by
  split_ifs <;> assumption

theorem pen4b_one_le (S : Finset ℕ) (c : ℕ) : 1 ≤ pen4b S c := by
  have n1 : (1 : ℚ) ≤ 1 := le_refl 1
  unfold pen4b
  -- one application per branch of the definition, in the order 5, 11, 19, 23, 29, 31, 37, 43,
  -- 47, 53, 59, 61, 71, 73, 79, 89, 107, 109, 113, 127
  exact g2_ite _ _ _ (g2_ite _ _ _ n1 (by norm_num)) <|
    g2_ite _ _ _ (g2_ite _ _ _ n1 (by norm_num)) <|
    g2_ite _ _ _ (g2_ite _ _ _ n1 (by norm_num)) <|
    g2_ite _ _ _ (by norm_num) <|
    g2_ite _ _ _ (by norm_num) <|
    g2_ite _ _ _ (g2_ite _ _ _ n1 (by norm_num)) <|
    g2_ite _ _ _ (g2_ite _ _ _ n1 (by norm_num)) <|
    g2_ite _ _ _ (by norm_num) <|
    g2_ite _ _ _ (by norm_num) <|
    g2_ite _ _ _ (by norm_num) <|
    g2_ite _ _ _ (by norm_num) <|
    g2_ite _ _ _ (by norm_num) <|
    g2_ite _ _ _ (by norm_num) <|
    g2_ite _ _ _ (by norm_num) <|
    g2_ite _ _ _ (by norm_num) <|
    g2_ite _ _ _ (by norm_num) <|
    g2_ite _ _ _ (by norm_num) <|
    g2_ite _ _ _ (by norm_num) <|
    g2_ite _ _ _ (by norm_num) <|
    g2_ite _ _ _ (by norm_num) n1

theorem bud4b_dvd (c : ℕ) (hc : c ∈ ({5, 11, 19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 71, 73, 79, 89, 107, 109, 113, 127} : Finset ℕ)) : 3 ^ bud4b c ∣ c + 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [bud4b]

/-- A product over a subset `S` of the twenty-element set is a product of twenty factors,
one for each possible member. -/
lemma g2_prod_expand (S : Finset ℕ)
    (hS : S ⊆ ({5, 11, 19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 71, 73, 79, 89, 107, 109, 113, 127} : Finset ℕ))
    (f : ℕ → ℚ) :
    ∏ c ∈ S, f c = (if 5 ∈ S then f 5 else 1) * ((if 11 ∈ S then f 11 else 1) *
      ((if 19 ∈ S then f 19 else 1) * ((if 23 ∈ S then f 23 else 1) *
      ((if 29 ∈ S then f 29 else 1) * ((if 31 ∈ S then f 31 else 1) *
      ((if 37 ∈ S then f 37 else 1) * ((if 43 ∈ S then f 43 else 1) *
      ((if 47 ∈ S then f 47 else 1) * ((if 53 ∈ S then f 53 else 1) *
      ((if 59 ∈ S then f 59 else 1) * ((if 61 ∈ S then f 61 else 1) *
      ((if 71 ∈ S then f 71 else 1) * ((if 73 ∈ S then f 73 else 1) *
      ((if 79 ∈ S then f 79 else 1) * ((if 89 ∈ S then f 89 else 1) *
      ((if 107 ∈ S then f 107 else 1) * ((if 109 ∈ S then f 109 else 1) *
      ((if 113 ∈ S then f 113 else 1) *
      (if 127 ∈ S then f 127 else 1))))))))))))))))))) := by
  have h : ∏ c ∈ S, f c =
      ∏ c ∈ ({5, 11, 19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 71, 73, 79, 89, 107, 109, 113, 127} : Finset ℕ),
        if c ∈ S then f c else 1 := by
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hS]
  rw [h, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
    Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp),
    Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp),
    Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp),
    Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp),
    Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp),
    Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton]

/-- The same for a sum. -/
lemma g2_sum_expand (S : Finset ℕ)
    (hS : S ⊆ ({5, 11, 19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 71, 73, 79, 89, 107, 109, 113, 127} : Finset ℕ))
    (f : ℕ → ℕ) :
    ∑ c ∈ S, f c = (if 5 ∈ S then f 5 else 0) + ((if 11 ∈ S then f 11 else 0) +
      ((if 19 ∈ S then f 19 else 0) + ((if 23 ∈ S then f 23 else 0) +
      ((if 29 ∈ S then f 29 else 0) + ((if 31 ∈ S then f 31 else 0) +
      ((if 37 ∈ S then f 37 else 0) + ((if 43 ∈ S then f 43 else 0) +
      ((if 47 ∈ S then f 47 else 0) + ((if 53 ∈ S then f 53 else 0) +
      ((if 59 ∈ S then f 59 else 0) + ((if 61 ∈ S then f 61 else 0) +
      ((if 71 ∈ S then f 71 else 0) + ((if 73 ∈ S then f 73 else 0) +
      ((if 79 ∈ S then f 79 else 0) + ((if 89 ∈ S then f 89 else 0) +
      ((if 107 ∈ S then f 107 else 0) + ((if 109 ∈ S then f 109 else 0) +
      ((if 113 ∈ S then f 113 else 0) +
      (if 127 ∈ S then f 127 else 0))))))))))))))))))) := by
  have h : ∑ c ∈ S, f c =
      ∑ c ∈ ({5, 11, 19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 71, 73, 79, 89, 107, 109, 113, 127} : Finset ℕ),
        if c ∈ S then f c else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS]
  rw [h, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]

lemma g2_pen4b_5 (S : Finset ℕ) :
    pen4b S 5 =
      if 19 ∈ S ∨ 29 ∈ S ∨ 59 ∈ S ∨ 79 ∈ S ∨ 89 ∈ S ∨ 109 ∈ S then 1 else 200 / 198 := by
  simp [pen4b]
lemma g2_pen4b_11 (S : Finset ℕ) : pen4b S 11 = if 43 ∈ S ∨ 109 ∈ S then 1 else 242 / 240 := by
  simp [pen4b]
lemma g2_pen4b_19 (S : Finset ℕ) : pen4b S 19 = if 37 ∈ S ∨ 113 ∈ S then 1 else 152 / 150 := by
  simp [pen4b]
lemma g2_pen4b_23 (S : Finset ℕ) : pen4b S 23 = 230 / 228 := by simp [pen4b]
lemma g2_pen4b_29 (S : Finset ℕ) : pen4b S 29 = 464 / 462 := by simp [pen4b]
lemma g2_pen4b_31 (S : Finset ℕ) : pen4b S 31 = if 61 ∈ S then 1 else 620 / 618 := by
  simp [pen4b]
lemma g2_pen4b_37 (S : Finset ℕ) : pen4b S 37 = if 73 ∈ S then 1 else 740 / 738 := by
  simp [pen4b]
lemma g2_pen4b_43 (S : Finset ℕ) : pen4b S 43 = 860 / 858 := by simp [pen4b]
lemma g2_pen4b_47 (S : Finset ℕ) : pen4b S 47 = 752 / 750 := by simp [pen4b]
lemma g2_pen4b_53 (S : Finset ℕ) : pen4b S 53 = 212 / 210 := by simp [pen4b]
lemma g2_pen4b_59 (S : Finset ℕ) : pen4b S 59 = 1298 / 1296 := by simp [pen4b]
lemma g2_pen4b_61 (S : Finset ℕ) : pen4b S 61 = 488 / 486 := by simp [pen4b]
lemma g2_pen4b_71 (S : Finset ℕ) : pen4b S 71 = 284 / 282 := by simp [pen4b]
lemma g2_pen4b_73 (S : Finset ℕ) : pen4b S 73 = 1460 / 1458 := by simp [pen4b]
lemma g2_pen4b_79 (S : Finset ℕ) : pen4b S 79 = 158 / 156 := by simp [pen4b]
lemma g2_pen4b_89 (S : Finset ℕ) : pen4b S 89 = 1424 / 1422 := by simp [pen4b]
lemma g2_pen4b_107 (S : Finset ℕ) : pen4b S 107 = 1070 / 1068 := by simp [pen4b]
lemma g2_pen4b_109 (S : Finset ℕ) : pen4b S 109 = 2180 / 2178 := by simp [pen4b]
lemma g2_pen4b_113 (S : Finset ℕ) : pen4b S 113 = 1130 / 1128 := by simp [pen4b]
lemma g2_pen4b_127 (S : Finset ℕ) : pen4b S 127 = 2540 / 2538 := by simp [pen4b]

lemma g2_bud4b_vals : bud4b 5 = 1 ∧ bud4b 11 = 1 ∧ bud4b 19 = 0 ∧ bud4b 23 = 1 ∧ bud4b 29 = 1 ∧
    bud4b 31 = 0 ∧ bud4b 37 = 0 ∧ bud4b 43 = 0 ∧ bud4b 47 = 1 ∧ bud4b 53 = 3 ∧ bud4b 59 = 1 ∧
    bud4b 61 = 0 ∧ bud4b 71 = 2 ∧ bud4b 73 = 0 ∧ bud4b 79 = 0 ∧ bud4b 89 = 2 ∧ bud4b 107 = 3 ∧
    bud4b 109 = 0 ∧ bud4b 113 = 1 ∧ bud4b 127 = 0 := by
  simp [bud4b]

/-- Group B: the members 47, 53, 71, 107 (budgets 1, 3, 2, 3) against `132 / 130` per budget
unit, and the member 127, which costs no budget. None of them interacts with the rest. The
largest ratio `212992 / 209385` (about `1.017227`) is reached at 47 and 127. -/
lemma g2_groupB (a47 a53 a71 a107 a127 : Prop) [Decidable a47] [Decidable a53] [Decidable a71]
    [Decidable a107] [Decidable a127] :
    (if a47 then ((47 : ℚ) + 1) / 47 * (752 / 750) else 1) *
      (if a53 then ((53 : ℚ) + 1) / 53 * (212 / 210) else 1) *
      (if a71 then ((71 : ℚ) + 1) / 71 * (284 / 282) else 1) *
      (if a107 then ((107 : ℚ) + 1) / 107 * (1070 / 1068) else 1) *
      (if a127 then ((127 : ℚ) + 1) / 127 * (2540 / 2538) else 1) ≤
    1018 / 1000 * (132 / 130) ^ (((if a47 then 1 else 0) + (if a53 then 3 else 0) +
      (if a71 then 2 else 0) + (if a107 then 3 else 0) : ℕ)) := by
  by_cases h47 : a47 <;> by_cases h53 : a53 <;> by_cases h71 : a71 <;> by_cases h107 : a107 <;>
    by_cases h127 : a127 <;> simp only [h47, h53, h71, h107, h127, if_true, if_false] <;>
    norm_num

/-- At most one of five propositions holds: six cases. -/
lemma g2_six (a b c d e : Prop) (hab : ¬ (a ∧ b)) (hac : ¬ (a ∧ c)) (had : ¬ (a ∧ d))
    (hae : ¬ (a ∧ e)) (hbc : ¬ (b ∧ c)) (hbd : ¬ (b ∧ d)) (hbe : ¬ (b ∧ e)) (hcd : ¬ (c ∧ d))
    (hce : ¬ (c ∧ e)) (hde : ¬ (d ∧ e)) :
    (¬ a ∧ ¬ b ∧ ¬ c ∧ ¬ d ∧ ¬ e) ∨ (a ∧ ¬ b ∧ ¬ c ∧ ¬ d ∧ ¬ e) ∨ (¬ a ∧ b ∧ ¬ c ∧ ¬ d ∧ ¬ e) ∨
      (¬ a ∧ ¬ b ∧ c ∧ ¬ d ∧ ¬ e) ∨ (¬ a ∧ ¬ b ∧ ¬ c ∧ d ∧ ¬ e) ∨ (¬ a ∧ ¬ b ∧ ¬ c ∧ ¬ d ∧ e) := by
  by_cases ha : a
  · exact Or.inr (Or.inl ⟨ha, fun hb => hab ⟨ha, hb⟩, fun hc => hac ⟨ha, hc⟩,
      fun hd => had ⟨ha, hd⟩, fun he => hae ⟨ha, he⟩⟩)
  by_cases hb : b
  · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, fun hc => hbc ⟨hb, hc⟩, fun hd => hbd ⟨hb, hd⟩,
      fun he => hbe ⟨hb, he⟩⟩))
  by_cases hc : c
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb, hc, fun hd => hcd ⟨hc, hd⟩,
      fun he => hce ⟨hc, he⟩⟩)))
  by_cases hd : d
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb, hc, hd, fun he => hde ⟨hd, he⟩⟩))))
  by_cases he : e
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hb, hc, hd, he⟩))))
  · exact Or.inl ⟨ha, hb, hc, hd, he⟩

/-- Not both of `a` and `b`, and `c` only together with `b`: four cases. -/
lemma g2_four (a b c : Prop) (hab : ¬ (a ∧ b)) (hcb : c → b) :
    (¬ a ∧ ¬ b ∧ ¬ c) ∨ (a ∧ ¬ b ∧ ¬ c) ∨ (¬ a ∧ b ∧ ¬ c) ∨ (¬ a ∧ b ∧ c) := by
  by_cases hb : b
  · have ha : ¬ a := fun h => hab ⟨h, hb⟩
    by_cases hc : c
    · exact Or.inr (Or.inr (Or.inr ⟨ha, hb, hc⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, hc⟩))
  · have hc : ¬ c := fun h => hb (hcb h)
    by_cases ha : a
    · exact Or.inr (Or.inl ⟨ha, hb, hc⟩)
    · exact Or.inl ⟨ha, hb, hc⟩

/-- Group V: the fixed members 5 and 11 with every member that interacts with them or with the
three exclusions: 19, 23, 29, 31, 37, 43, 59, 61, 73, 79, 89, 109, 113. Budgets inside the
group: 23, 29, 59, 113 cost 1 and 89 costs 2 (the two units of 5 and 11 are counted outside).
The case tree has 56 leaves: 8 with 19 present and 48 with 19 absent. The largest ratio
`51200 / 34749` (about `1.473424`) is reached at 19, 37, 43, 73. -/
lemma g2_groupV (a19 a23 a29 a31 a37 a43 a59 a61 a73 a79 a89 a109 a113 : Prop)
    [Decidable a19] [Decidable a23] [Decidable a29] [Decidable a31] [Decidable a37]
    [Decidable a43] [Decidable a59] [Decidable a61] [Decidable a73] [Decidable a79]
    [Decidable a89] [Decidable a109] [Decidable a113]
    (hv1 : ¬ (a19 ∧ a23)) (hv2 : ¬ (a19 ∧ a31)) (hv3 : ¬ (a23 ∧ a31))
    (k1 : ¬ (a19 ∧ a29)) (k2 : ¬ (a19 ∧ a59)) (k3 : ¬ (a19 ∧ a79)) (k4 : ¬ (a19 ∧ a89))
    (k5 : ¬ (a19 ∧ a109))
    (h1 : ¬ (a29 ∧ a59)) (h2 : ¬ (a29 ∧ a79)) (h3 : ¬ (a29 ∧ a89)) (h4 : ¬ (a29 ∧ a109))
    (h5 : ¬ (a59 ∧ a79)) (h6 : ¬ (a59 ∧ a89)) (h7 : ¬ (a59 ∧ a109)) (h8 : ¬ (a79 ∧ a89))
    (h9 : ¬ (a79 ∧ a109)) (h10 : ¬ (a89 ∧ a109))
    (hpar19 : ¬ (a37 ∧ a113))
    (hch37 : a37 → a19) (hch113 : a113 → a19) (hch61 : a61 → a31) (hch73 : a73 → a37) :
    ((5 : ℚ) + 1) / 5 * (if a19 ∨ a29 ∨ a59 ∨ a79 ∨ a89 ∨ a109 then 1 else 200 / 198) *
      (((11 : ℚ) + 1) / 11 * (if a43 ∨ a109 then 1 else 242 / 240)) *
      (if a19 then ((19 : ℚ) + 1) / 19 * (if a37 ∨ a113 then 1 else 152 / 150) else 1) *
      (if a23 then ((23 : ℚ) + 1) / 23 * (230 / 228) else 1) *
      (if a29 then ((29 : ℚ) + 1) / 29 * (464 / 462) else 1) *
      (if a31 then ((31 : ℚ) + 1) / 31 * (if a61 then 1 else 620 / 618) else 1) *
      (if a37 then ((37 : ℚ) + 1) / 37 * (if a73 then 1 else 740 / 738) else 1) *
      (if a43 then ((43 : ℚ) + 1) / 43 * (860 / 858) else 1) *
      (if a59 then ((59 : ℚ) + 1) / 59 * (1298 / 1296) else 1) *
      (if a61 then ((61 : ℚ) + 1) / 61 * (488 / 486) else 1) *
      (if a73 then ((73 : ℚ) + 1) / 73 * (1460 / 1458) else 1) *
      (if a79 then ((79 : ℚ) + 1) / 79 * (158 / 156) else 1) *
      (if a89 then ((89 : ℚ) + 1) / 89 * (1424 / 1422) else 1) *
      (if a109 then ((109 : ℚ) + 1) / 109 * (2180 / 2178) else 1) *
      (if a113 then ((113 : ℚ) + 1) / 113 * (1130 / 1128) else 1) ≤
    1474 / 1000 * (132 / 130) ^ (((if a23 then 1 else 0) + (if a29 then 1 else 0) +
      (if a59 then 1 else 0) + (if a89 then 2 else 0) + (if a113 then 1 else 0) : ℕ)) := by
  by_cases g19 : a19
  · -- 19 present: 23, 31, 61 and the other parents of 5 are absent
    have g23 : ¬ a23 := fun h => hv1 ⟨g19, h⟩
    have g31 : ¬ a31 := fun h => hv2 ⟨g19, h⟩
    have g61 : ¬ a61 := fun h => g31 (hch61 h)
    have g29 : ¬ a29 := fun h => k1 ⟨g19, h⟩
    have g59 : ¬ a59 := fun h => k2 ⟨g19, h⟩
    have g79 : ¬ a79 := fun h => k3 ⟨g19, h⟩
    have g89 : ¬ a89 := fun h => k4 ⟨g19, h⟩
    have g109 : ¬ a109 := fun h => k5 ⟨g19, h⟩
    rcases g2_four a113 a37 a73 (fun h => hpar19 ⟨h.2, h.1⟩) hch73 with
      ⟨g113, g37, g73⟩ | ⟨g113, g37, g73⟩ | ⟨g113, g37, g73⟩ | ⟨g113, g37, g73⟩ <;>
    by_cases g43 : a43 <;>
    simp only [g19, g23, g29, g31, g37, g43, g59, g61, g73, g79, g89, g109, g113, if_true,
      if_false, or_self, or_true, or_false] <;>
    norm_num
  · -- 19 absent: 37, 113, 73 are absent
    have g37 : ¬ a37 := fun h => g19 (hch37 h)
    have g113 : ¬ a113 := fun h => g19 (hch113 h)
    have g73 : ¬ a73 := fun h => g37 (hch73 h)
    rcases g2_six a29 a59 a79 a89 a109 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 with
      ⟨g29, g59, g79, g89, g109⟩ | ⟨g29, g59, g79, g89, g109⟩ | ⟨g29, g59, g79, g89, g109⟩ |
      ⟨g29, g59, g79, g89, g109⟩ | ⟨g29, g59, g79, g89, g109⟩ | ⟨g29, g59, g79, g89, g109⟩ <;>
    rcases g2_four a23 a31 a61 hv3 hch61 with
      ⟨g23, g31, g61⟩ | ⟨g23, g31, g61⟩ | ⟨g23, g31, g61⟩ | ⟨g23, g31, g61⟩ <;>
    by_cases g43 : a43 <;>
    simp only [g19, g23, g29, g31, g37, g43, g59, g61, g73, g79, g89, g109, g113, if_true,
      if_false, or_self, or_true, or_false] <;>
    norm_num

/-- The two group bounds multiply, and the budget turns into at most four powers of
`132 / 130` (the members 5 and 11 use two of the six units). -/
lemma g2_combine
    (x5 x11 x19 x23 x29 x31 x37 x43 x47 x53 x59 x61 x71 x73 x79 x89 x107 x109 x113 x127 : ℚ)
    (bV bB m : ℕ)
    (hV : x5 * x11 * x19 * x23 * x29 * x31 * x37 * x43 * x59 * x61 * x73 * x79 * x89 * x109 *
      x113 ≤ 1474 / 1000 * (132 / 130) ^ bV)
    (hB0 : 0 ≤ x47 * x53 * x71 * x107 * x127)
    (hB : x47 * x53 * x71 * x107 * x127 ≤ 1018 / 1000 * (132 / 130) ^ bB)
    (hb : bV + bB + m ≤ 4) :
    x5 * (x11 * (x19 * (x23 * (x29 * (x31 * (x37 * (x43 * (x47 * (x53 * (x59 * (x61 * (x71 *
      (x73 * (x79 * (x89 * (x107 * (x109 * (x113 * x127)))))))))))))))))) * (132 / 130) ^ m ≤
      1596 / 1000 := by
  have hr : (132 / 130 : ℚ) ^ (bV + bB + m) ≤ (132 / 130) ^ 4 :=
    pow_le_pow_right₀ (by norm_num) hb
  have hm : (0 : ℚ) ≤ (132 / 130) ^ m := by positivity
  have h1 : x5 * x11 * x19 * x23 * x29 * x31 * x37 * x43 * x59 * x61 * x73 * x79 * x89 * x109 *
      x113 * (x47 * x53 * x71 * x107 * x127) ≤
      1474 / 1000 * (132 / 130) ^ bV * (1018 / 1000 * (132 / 130) ^ bB) :=
    mul_le_mul hV hB hB0 (by positivity)
  calc x5 * (x11 * (x19 * (x23 * (x29 * (x31 * (x37 * (x43 * (x47 * (x53 * (x59 * (x61 * (x71 *
        (x73 * (x79 * (x89 * (x107 * (x109 * (x113 * x127)))))))))))))))))) * (132 / 130) ^ m
      = x5 * x11 * x19 * x23 * x29 * x31 * x37 * x43 * x59 * x61 * x73 * x79 * x89 * x109 *
        x113 * (x47 * x53 * x71 * x107 * x127) * (132 / 130) ^ m := by ring
    _ ≤ 1474 / 1000 * (132 / 130) ^ bV * (1018 / 1000 * (132 / 130) ^ bB) * (132 / 130) ^ m :=
        mul_le_mul_of_nonneg_right h1 hm
    _ = 1474 / 1000 * (1018 / 1000) * (132 / 130) ^ (bV + bB + m) := by
        rw [pow_add, pow_add]; ring
    _ ≤ 1474 / 1000 * (1018 / 1000) * (132 / 130) ^ 4 :=
        mul_le_mul_of_nonneg_left hr (by norm_num)
    _ ≤ 1596 / 1000 := by norm_num

/-- The budget inequality with one natural number per possible member other than 5 and 11
(these two use one unit each). Stated for plain numbers and proved by `linarith`, which is
immediate; `omega` was measured at about ten seconds on these nineteen unknowns. -/
lemma g2_budget (b19 b23 b29 b31 b37 b43 b47 b53 b59 b61 b71 b73 b79 b89 b107 b109 b113 b127
    m : ℕ)
    (hb : 1 + (1 + (b19 + (b23 + (b29 + (b31 + (b37 + (b43 + (b47 + (b53 + (b59 + (b61 + (b71 +
      (b73 + (b79 + (b89 + (b107 + (b109 + (b113 + b127)))))))))))))))))) + m ≤ 6) :
    b23 + b29 + b59 + b89 + b113 + (b47 + b53 + b71 + b107) + m ≤ 4 := by
  linarith

/-- The product of the weights times the free units is at most `1596 / 1000`
(the exact maximum is about `1.593190`). -/
lemma g2_key (S : Finset ℕ)
    (hS : S ⊆ ({5, 11, 19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 71, 73, 79, 89, 107, 109, 113, 127} : Finset ℕ))
    (h5 : 5 ∈ S) (h11 : 11 ∈ S)
    (hv1 : ¬ (19 ∈ S ∧ 23 ∈ S)) (hv2 : ¬ (19 ∈ S ∧ 31 ∈ S)) (hv3 : ¬ (23 ∈ S ∧ 31 ∈ S))
    (hpar5 : ∀ a ∈ ({19, 29, 59, 79, 89, 109} : Finset ℕ), ∀ b ∈ ({19, 29, 59, 79, 89, 109} : Finset ℕ),
      a ∈ S → b ∈ S → a = b)
    (hpar19 : ¬ (37 ∈ S ∧ 113 ∈ S))
    (hch37 : 37 ∈ S → 19 ∈ S) (hch113 : 113 ∈ S → 19 ∈ S) (hch61 : 61 ∈ S → 31 ∈ S)
    (hch73 : 73 ∈ S → 37 ∈ S) (m : ℕ) (hb : (∑ c ∈ S, bud4b c) + m ≤ 6) :
    (∏ c ∈ S, (((c : ℚ) + 1) / c * pen4b S c)) * (132 / 130) ^ m ≤ 1596 / 1000 := by
  have k1 : ¬ (19 ∈ S ∧ 29 ∈ S) := fun h =>
    absurd (hpar5 19 (by simp) 29 (by simp) h.1 h.2) (by norm_num)
  have k2 : ¬ (19 ∈ S ∧ 59 ∈ S) := fun h =>
    absurd (hpar5 19 (by simp) 59 (by simp) h.1 h.2) (by norm_num)
  have k3 : ¬ (19 ∈ S ∧ 79 ∈ S) := fun h =>
    absurd (hpar5 19 (by simp) 79 (by simp) h.1 h.2) (by norm_num)
  have k4 : ¬ (19 ∈ S ∧ 89 ∈ S) := fun h =>
    absurd (hpar5 19 (by simp) 89 (by simp) h.1 h.2) (by norm_num)
  have k5 : ¬ (19 ∈ S ∧ 109 ∈ S) := fun h =>
    absurd (hpar5 19 (by simp) 109 (by simp) h.1 h.2) (by norm_num)
  have g1 : ¬ (29 ∈ S ∧ 59 ∈ S) := fun h =>
    absurd (hpar5 29 (by simp) 59 (by simp) h.1 h.2) (by norm_num)
  have g2 : ¬ (29 ∈ S ∧ 79 ∈ S) := fun h =>
    absurd (hpar5 29 (by simp) 79 (by simp) h.1 h.2) (by norm_num)
  have g3 : ¬ (29 ∈ S ∧ 89 ∈ S) := fun h =>
    absurd (hpar5 29 (by simp) 89 (by simp) h.1 h.2) (by norm_num)
  have g4 : ¬ (29 ∈ S ∧ 109 ∈ S) := fun h =>
    absurd (hpar5 29 (by simp) 109 (by simp) h.1 h.2) (by norm_num)
  have g5 : ¬ (59 ∈ S ∧ 79 ∈ S) := fun h =>
    absurd (hpar5 59 (by simp) 79 (by simp) h.1 h.2) (by norm_num)
  have g6 : ¬ (59 ∈ S ∧ 89 ∈ S) := fun h =>
    absurd (hpar5 59 (by simp) 89 (by simp) h.1 h.2) (by norm_num)
  have g7 : ¬ (59 ∈ S ∧ 109 ∈ S) := fun h =>
    absurd (hpar5 59 (by simp) 109 (by simp) h.1 h.2) (by norm_num)
  have g8 : ¬ (79 ∈ S ∧ 89 ∈ S) := fun h =>
    absurd (hpar5 79 (by simp) 89 (by simp) h.1 h.2) (by norm_num)
  have g9 : ¬ (79 ∈ S ∧ 109 ∈ S) := fun h =>
    absurd (hpar5 79 (by simp) 109 (by simp) h.1 h.2) (by norm_num)
  have g10 : ¬ (89 ∈ S ∧ 109 ∈ S) := fun h =>
    absurd (hpar5 89 (by simp) 109 (by simp) h.1 h.2) (by norm_num)
  rw [g2_sum_expand S hS] at hb
  rw [g2_prod_expand S hS]
  simp only [g2_bud4b_vals, h5, h11, if_true] at hb
  simp only [g2_pen4b_5, g2_pen4b_11, g2_pen4b_19, g2_pen4b_23, g2_pen4b_29, g2_pen4b_31,
    g2_pen4b_37, g2_pen4b_43, g2_pen4b_47, g2_pen4b_53, g2_pen4b_59, g2_pen4b_61, g2_pen4b_71,
    g2_pen4b_73, g2_pen4b_79, g2_pen4b_89, g2_pen4b_107, g2_pen4b_109, g2_pen4b_113,
    g2_pen4b_127, Nat.cast_ofNat, h5, h11, if_true]
  exact g2_combine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m
    (g2_groupV (19 ∈ S) (23 ∈ S) (29 ∈ S) (31 ∈ S) (37 ∈ S) (43 ∈ S) (59 ∈ S) (61 ∈ S) (73 ∈ S)
      (79 ∈ S) (89 ∈ S) (109 ∈ S) (113 ∈ S) hv1 hv2 hv3 k1 k2 k3 k4 k5 g1 g2 g3 g4 g5 g6 g7 g8 g9
      g10 hpar19 hch37 hch113 hch61 hch73)
    (by positivity)
    (g2_groupB (47 ∈ S) (53 ∈ S) (71 ∈ S) (107 ∈ S) (127 ∈ S))
    (g2_budget _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m hb)

theorem final_num4b (p m : ℕ) (S : Finset ℕ)
    (hS : S ⊆ ({5, 11, 19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 71, 73, 79, 89, 107, 109, 113, 127} : Finset ℕ))
    (h5 : 5 ∈ S) (h11 : 11 ∈ S)
    (hv1 : ¬ (19 ∈ S ∧ 23 ∈ S)) (hv2 : ¬ (19 ∈ S ∧ 31 ∈ S)) (hv3 : ¬ (23 ∈ S ∧ 31 ∈ S))
    (hpar5 : ∀ a ∈ ({19, 29, 59, 79, 89, 109} : Finset ℕ), ∀ b ∈ ({19, 29, 59, 79, 89, 109} : Finset ℕ),
      a ∈ S → b ∈ S → a = b)
    (hpar11 : ¬ (43 ∈ S ∧ 109 ∈ S))
    (hpar19 : ¬ (37 ∈ S ∧ 113 ∈ S))
    (hch37 : 37 ∈ S → 19 ∈ S) (hch113 : 113 ∈ S → 19 ∈ S) (hch61 : 61 ∈ S → 31 ∈ S) (hch73 : 73 ∈ S → 37 ∈ S)
    (hp : 400 < p) (hb : (∑ c ∈ S, bud4b c) + m ≤ 6) :
    (2048 / 2047 : ℚ) * (804 / 802) * (∏ c ∈ S, (((c : ℚ) + 1) / c * pen4b S c)) * (132 / 130) ^ m
        * ((2 : ℚ) ^ p + 1) * 8 ^ 4 < 9 ^ 4 * 2 ^ p := by
  -- the hypothesis hpar11 is true in the application but the bound does not need it
  have _hunused := hpar11
  have hx : (2 : ℚ) ^ 12 ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) (by omega)
  have hx1 : (0 : ℚ) ≤ 2 ^ p + 1 := by positivity
  linarith [mul_le_mul_of_nonneg_right
    (g2_key S hS h5 h11 hv1 hv2 hv3 hpar5 hpar19 hch37 hch113 hch61 hch73 m hb) hx1]

end OMA.K4b

/-- For `k = 4` every solution contains 5, 11 and at least two of 19, 23, 31. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R3.H1 := by
  intro p hp h400 h3 T hT E
  have h5 : 5 ∈ T := OMA.K5.five_forced p hp h400 h3 4 (by norm_num) (by norm_num) T hT E
  have h11 : 11 ∈ T := OMA.K4.eleven_forced p hp h400 h3 T hT E h5
  refine ⟨h5, h11, ?_⟩
  by_contra hno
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
  have hcl := OMA.K4.closure hT' E
  have uniq := OMA.K4.uniq_parent hT' E
  obtain ⟨q0, hq0T, hq0, hq03⟩ := OMA.K4.root_carrier hT' hp h400 h3 E
  -- step 2: q0 uses one unit of the 3-adic budget 2 * 4 - 1, so every set without q0 has 6 left
  have budget : ∀ C : Finset ℕ, C ⊆ T → q0 ∉ C → ∀ b : ℕ → ℕ, (∀ c ∈ C, 3 ^ b c ∣ c + 1) →
      (∑ c ∈ C, b c) ≤ 6 := by
    intro C hC hq0C b hb
    have h := OMA.K4.three_budget (k := 4) hT' hodd E (insert q0 C) (insert_subset hq0T hC)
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
  -- step 3: the members up to 127 lie in the twenty-element set, and 5 and 11 are two of them
  have hSU := OMA.K4b.small_members4b T hT hcl
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℕ, S = T.filter (fun c => c ≤ 127) := ⟨_, rfl⟩
  have hSmem : ∀ c, c ∈ S → c ∈ T ∧ c ≤ 127 := fun c hc => by
    rw [hSdef] at hc
    exact mem_filter.mp hc
  have hmemS : ∀ c, c ∈ T → c ≤ 127 → c ∈ S := fun c hc hle => by
    rw [hSdef]
    exact mem_filter.mpr ⟨hc, hle⟩
  have hS : S ⊆
      ({5, 11, 19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 71, 73, 79, 89, 107, 109, 113, 127} : Finset ℕ) :=
    fun c hc => hSU c (hSmem c hc).1 (hSmem c hc).2
  have h5S : 5 ∈ S := hmemS 5 h5 (by norm_num)
  have h11S : 11 ∈ S := hmemS 11 h11 (by norm_num)
  -- step 4: the hypotheses of the numeric bound. At most one of 19, 23, 31 is a member.
  have hv1 : ¬ (19 ∈ S ∧ 23 ∈ S) := fun h =>
    hno (Or.inl ⟨(hSmem 19 h.1).1, (hSmem 23 h.2).1⟩)
  have hv2 : ¬ (19 ∈ S ∧ 31 ∈ S) := fun h =>
    hno (Or.inr (Or.inl ⟨(hSmem 19 h.1).1, (hSmem 31 h.2).1⟩))
  have hv3 : ¬ (23 ∈ S ∧ 31 ∈ S) := fun h =>
    hno (Or.inr (Or.inr ⟨(hSmem 23 h.1).1, (hSmem 31 h.2).1⟩))
  -- A member has one parent. Two members of {19, 29, 59, 79, 89, 109} are both parents of 5,
  -- 43 and 109 are both parents of 11, and 37 and 113 are both parents of 19.
  have hd5 : ∀ a ∈ ({19, 29, 59, 79, 89, 109} : Finset ℕ), 5 ∣ a + 1 := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hpar5 : ∀ a ∈ ({19, 29, 59, 79, 89, 109} : Finset ℕ),
      ∀ b ∈ ({19, 29, 59, 79, 89, 109} : Finset ℕ), a ∈ S → b ∈ S → a = b :=
    fun a ha b hb haS hbS =>
      uniq 5 h5 a (hSmem a haS).1 b (hSmem b hbS).1 (hd5 a ha) (hd5 b hb)
  have hpar11 : ¬ (43 ∈ S ∧ 109 ∈ S) := fun h => by
    have e := uniq 11 h11 43 (hSmem 43 h.1).1 109 (hSmem 109 h.2).1 (by norm_num) (by norm_num)
    omega
  have hpar19 : ¬ (37 ∈ S ∧ 113 ∈ S) := fun h => by
    have h37 := (hSmem 37 h.1).1
    have h113 := (hSmem 113 h.2).1
    have h19 : 19 ∈ T := hcl 37 h37 19 (by norm_num) (by norm_num) (by norm_num)
    have e := uniq 19 h19 37 h37 113 h113 (by norm_num) (by norm_num)
    omega
  -- A member brings its children: 19 divides 37 + 1 and 113 + 1, 31 divides 61 + 1, 37 divides 73 + 1.
  have hch37 : 37 ∈ S → 19 ∈ S := fun h =>
    hmemS 19 (hcl 37 (hSmem 37 h).1 19 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hch113 : 113 ∈ S → 19 ∈ S := fun h =>
    hmemS 19 (hcl 113 (hSmem 113 h).1 19 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hch61 : 61 ∈ S → 31 ∈ S := fun h =>
    hmemS 31 (hcl 61 (hSmem 61 h).1 31 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  have hch73 : 73 ∈ S → 37 ∈ S := fun h =>
    hmemS 37 (hcl 73 (hSmem 73 h).1 37 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
  -- a member x up to 127 with c ∣ x + 1 is the only parent of c, so c has no parent above 127
  have par : ∀ c ∈ T, ∀ x ∈ S, c ∣ x + 1 → ∀ l ∈ T, 127 < l → c ∣ l + 1 → False := by
    intro c hc x hx hcx l hl hl127 hd
    have h1 := uniq c hc x (hSmem x hx).1 l hl hcx hd
    have h2 := (hSmem x hx).2
    omega
  -- step 5: a member l > 127 with the child c and 3 ∤ l + 1 has (l + 1) / (l - 1) ≤ pen4b S c
  have hg : ∀ c ∈ T, c ≤ 127 → ∀ l ∈ T, 127 < l → c ∣ l + 1 → ¬ 3 ∣ l + 1 →
      ((l : ℚ) + 1) / ((l : ℚ) - 1) ≤ OMA.K4b.pen4b S c := by
    intro c hc hc127 l hl hl127 hd hn3
    have hc20 := hSU c hc hc127
    simp only [mem_insert, mem_singleton] at hc20
    rcases hc20 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases hx : 19 ∈ S ∨ 29 ∈ S ∨ 59 ∈ S ∨ 79 ∈ S ∨ 89 ∈ S ∨ 109 ∈ S
      · rcases hx with hx | hx | hx | hx | hx | hx
        · exact (par 5 hc 19 hx (by norm_num) l hl hl127 hd).elim
        · exact (par 5 hc 29 hx (by norm_num) l hl hl127 hd).elim
        · exact (par 5 hc 59 hx (by norm_num) l hl hl127 hd).elim
        · exact (par 5 hc 79 hx (by norm_num) l hl hl127 hd).elim
        · exact (par 5 hc 89 hx (by norm_num) l hl hl127 hd).elim
        · exact (par 5 hc 109 hx (by norm_num) l hl hl127 hd).elim
      · refine (key l 199 (by norm_num)
            (OMA.K4b.ncparent4b_5 T hT hcl l hl hl127 hd hn3)).trans ?_
        rw [OMA.K4b.g2_pen4b_5, if_neg hx]
        norm_num
    · by_cases hx : 43 ∈ S ∨ 109 ∈ S
      · rcases hx with hx | hx
        · exact (par 11 hc 43 hx (by norm_num) l hl hl127 hd).elim
        · exact (par 11 hc 109 hx (by norm_num) l hl hl127 hd).elim
      · refine (key l 241 (by norm_num)
            (OMA.K4b.ncparent4b_11 T hT hcl l hl hl127 hd hn3)).trans ?_
        rw [OMA.K4b.g2_pen4b_11, if_neg hx]
        norm_num
    · by_cases hx : 37 ∈ S ∨ 113 ∈ S
      · rcases hx with hx | hx
        · exact (par 19 hc 37 hx (by norm_num) l hl hl127 hd).elim
        · exact (par 19 hc 113 hx (by norm_num) l hl hl127 hd).elim
      · refine (key l 151 (by norm_num)
            (OMA.K4b.ncparent4b_19 T hT hcl l hl hl127 hd hn3)).trans ?_
        rw [OMA.K4b.g2_pen4b_19, if_neg hx]
        norm_num
    · refine (key l 229 (by norm_num)
          (OMA.K4b.ncparent4b_23 T hT hcl l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4b.g2_pen4b_23]
      norm_num
    · refine (key l 463 (by norm_num)
          (OMA.K4b.ncparent4b_29 T hT hcl l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4b.g2_pen4b_29]
      norm_num
    · by_cases hx : 61 ∈ S
      · exact (par 31 hc 61 hx (by norm_num) l hl hl127 hd).elim
      · refine (key l 619 (by norm_num)
            (OMA.K4b.ncparent4b_31 T hT hcl l hl hl127 hd hn3)).trans ?_
        rw [OMA.K4b.g2_pen4b_31, if_neg hx]
        norm_num
    · by_cases hx : 73 ∈ S
      · exact (par 37 hc 73 hx (by norm_num) l hl hl127 hd).elim
      · refine (key l 739 (by norm_num)
            (OMA.K4b.ncparent4b_37 T hT hcl l hl hl127 hd hn3)).trans ?_
        rw [OMA.K4b.g2_pen4b_37, if_neg hx]
        norm_num
    · refine (key l 859 (by norm_num)
          (OMA.K4b.ncparent4b_43 T hT hcl l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4b.g2_pen4b_43]
      norm_num
    · refine (key l 751 (by norm_num)
          (OMA.K4b.ncparent4b_47 T hT hcl l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4b.g2_pen4b_47]
      norm_num
    · refine (key l 211 (by norm_num)
          (OMA.K4b.ncparent4b_53 T hT hcl l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4b.g2_pen4b_53]
      norm_num
    · refine (key l 1297 (by norm_num)
          (OMA.K4b.ncparent4b_59 T hT hcl l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4b.g2_pen4b_59]
      norm_num
    · refine (key l 487 (by norm_num)
          (OMA.K4b.ncparent4b_61 T hT hcl l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4b.g2_pen4b_61]
      norm_num
    · refine (key l 283 (by norm_num)
          (OMA.K4b.ncparent4b_71 T hT hcl l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4b.g2_pen4b_71]
      norm_num
    · refine (key l 1459 (by norm_num)
          (OMA.K4b.ncparent4b_73 T hT hcl l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4b.g2_pen4b_73]
      norm_num
    · refine (key l 157 (by norm_num)
          (OMA.K4b.ncparent4b_79 T hT hcl l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4b.g2_pen4b_79]
      norm_num
    · refine (key l 1423 (by norm_num)
          (OMA.K4b.ncparent4b_89 T hT hcl l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4b.g2_pen4b_89]
      norm_num
    · refine (key l 1069 (by norm_num)
          (OMA.K4b.ncparent4b_107 T hT hcl l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4b.g2_pen4b_107]
      norm_num
    · refine (key l 2179 (by norm_num)
          (OMA.K4b.ncparent4b_109 T hT hcl l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4b.g2_pen4b_109]
      norm_num
    · refine (key l 1129 (by norm_num)
          (OMA.K4b.ncparent4b_113 T hT hcl l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4b.g2_pen4b_113]
      norm_num
    · refine (key l 2539 (by norm_num)
          (OMA.K4b.ncparent4b_127 T hT hcl l hl hl127 hd hn3)).trans ?_
      rw [OMA.K4b.g2_pen4b_127]
      norm_num
  -- step 6: the leaf bound, with the set Car of leaves above 127 that carry a factor 3
  have hmer : ∀ l ∈ T, 127 < l → ∀ g : ℕ, l + 1 = 2 ^ g → 13 ≤ g := fun l hl h127 g hlg =>
    OMA.K4.mersenne_exp13 l g (hT l hl).1 h127 hlg
  obtain ⟨Car, hCarT, hCar, hW⟩ :=
    OMA.K4.leaf_product_bound2 T hT' hcl uniq hmer (OMA.K4b.pen4b S) (OMA.K4b.pen4b_one_le S) hg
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
            exact (key l 131 (by norm_num) (OMA.K4.carrier_ge_131 l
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
    (fun c => if c ≤ 127 then OMA.K4b.bud4b c else 1)
    (fun c hc => by
      rcases mem_union.mp hc with h | h
      · simp only [if_pos (hSmem c h).2]
        exact OMA.K4b.bud4b_dvd c (hS h)
      · have hc' := hCar c (mem_of_mem_erase h)
        simp only [if_neg (not_le.mpr hc'.1), pow_one]
        exact hc'.2)
  have e1 : ∑ c ∈ S, (if c ≤ 127 then OMA.K4b.bud4b c else 1) = ∑ c ∈ S, OMA.K4b.bud4b c :=
    sum_congr rfl fun c hc => if_pos (hSmem c hc).2
  have e2 : ∑ c ∈ Car.erase q0, (if c ≤ 127 then OMA.K4b.bud4b c else 1) =
      (Car.erase q0).card := by
    rw [card_eq_sum_ones]
    exact sum_congr rfl fun c hc => if_neg (not_le.mpr (hCar c (mem_of_mem_erase hc)).1)
  rw [sum_union hdisj, e1, e2] at hbud
  -- step 9: the weight identity contradicts the numeric inequality
  have hweq := OMA.K4.weight_eq (k := 4) hT' (by omega) E
  have hfin := OMA.K4b.final_num4b p (Car.erase q0).card S hS h5S h11S hv1 hv2 hv3 hpar5 hpar11
    hpar19 hch37 hch113 hch61 hch73 h400 hbud
  have hP0 : (0 : ℚ) ≤ 2048 / 2047 * ∏ c ∈ S, (((c : ℚ) + 1) / c * OMA.K4b.pen4b S c) :=
    mul_nonneg (by norm_num) (prod_nonneg fun c _ =>
      mul_nonneg (by positivity) (zero_le_one.trans (OMA.K4b.pen4b_one_le S c)))
  have hpos : (0 : ℚ) ≤ ((2 : ℚ) ^ p + 1) * 8 ^ 4 := by positivity
  have hmul := mul_le_mul_of_nonneg_right (hW.trans (mul_le_mul_of_nonneg_left hcar hP0)) hpos
  linarith
