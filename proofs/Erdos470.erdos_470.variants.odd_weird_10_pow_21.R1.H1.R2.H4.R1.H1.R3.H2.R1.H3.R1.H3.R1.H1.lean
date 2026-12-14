import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1
import Mathlib
namespace OMA.E470TenPrimesNineDiv
theorem sigma_bound (m : ℕ) (hm : 0 < m) :
    (∑ d ∈ m.divisors, d) * ∏ p ∈ m.primeFactors, (p - 1) ≤ m * ∏ p ∈ m.primeFactors, p := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.prod_singleton, Finset.prod_singleton,
      Nat.sum_divisors_prime_pow hp]
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    have h := geom_sum_mul_add q (k + 1)
    rw [pow_succ] at h
    simp only [Nat.add_sub_cancel]
    linarith
  | zero => omega
  | one => simp
  | coprime a b ha hb hab iha ihb =>
    have h1 := iha (by omega)
    have h2 := ihb (by omega)
    rw [Nat.Coprime.sum_divisors_mul hab, Nat.Coprime.primeFactors_mul hab,
      Finset.prod_union hab.disjoint_primeFactors, Finset.prod_union hab.disjoint_primeFactors]
    calc (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) *
          ((∏ p ∈ a.primeFactors, (p - 1)) * ∏ p ∈ b.primeFactors, (p - 1))
        = ((∑ d ∈ a.divisors, d) * ∏ p ∈ a.primeFactors, (p - 1)) *
          ((∑ d ∈ b.divisors, d) * ∏ p ∈ b.primeFactors, (p - 1)) := by ring
      _ ≤ (a * ∏ p ∈ a.primeFactors, p) * (b * ∏ p ∈ b.primeFactors, p) := Nat.mul_le_mul h1 h2
      _ = a * b * ((∏ p ∈ a.primeFactors, p) * ∏ p ∈ b.primeFactors, p) := by ring

def g (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

def T : Finset ℕ := {23, 29, 31, 37, 41, 43, 47, 53, 59}

theorem prod_bound (S : Finset ℕ) (hc : S.card = 9) (hS : ∀ p ∈ S, p.Prime ∧ 23 ≤ p) :
    ∏ p ∈ S, g p ≤ ∏ p ∈ T, g p := by
  have hpos : ∀ p : ℕ, 23 ≤ p → 0 ≤ g p := by
    intro p hp
    have : (23 : ℚ) ≤ p := by exact_mod_cast hp
    exact div_nonneg (by linarith) (by linarith)
  have hB : ∀ p ∈ S \ T, g p ≤ 59 / 58 := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    obtain ⟨hpp, h13⟩ := hS p hp.1
    have h43 : 59 ≤ p := by
      by_contra hlt
      rw [not_le] at hlt
      have hT := hp.2
      interval_cases p <;> first | exact hT (by decide) | exact absurd hpp (by norm_num)
    have : (59 : ℚ) ≤ p := by exact_mod_cast h43
    rw [g, div_le_iff₀ (by linarith)]
    linarith
  have hD : ∀ p ∈ T \ S, (59 / 58 : ℚ) ≤ g p := by
    intro p hp
    have hp' := (Finset.mem_sdiff.1 hp).1
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [g]
  have hcard : (S \ T).card = (T \ S).card :=
    Finset.card_sdiff_comm (by rw [hc]; rfl)
  calc ∏ p ∈ S, g p = (∏ p ∈ S ∩ T, g p) * ∏ p ∈ S \ T, g p :=
        (Finset.prod_inter_mul_prod_sdiff S T g).symm
    _ ≤ (∏ p ∈ S ∩ T, g p) * ∏ _p ∈ S \ T, (59 / 58 : ℚ) := by
        apply mul_le_mul_of_nonneg_left
        · exact Finset.prod_le_prod (fun p hp => hpos p (hS p (Finset.mem_sdiff.1 hp).1).2) hB
        · exact Finset.prod_nonneg (fun p hp => hpos p (hS p (Finset.mem_inter.1 hp).1).2)
    _ = (∏ p ∈ S ∩ T, g p) * ∏ _p ∈ T \ S, (59 / 58 : ℚ) := by
        rw [Finset.prod_const, Finset.prod_const, hcard]
    _ ≤ (∏ p ∈ S ∩ T, g p) * ∏ p ∈ T \ S, g p := by
        apply mul_le_mul_of_nonneg_left
        · exact Finset.prod_le_prod (fun p _ => by norm_num) hD
        · exact Finset.prod_nonneg (fun p hp => hpos p (hS p (Finset.mem_inter.1 hp).1).2)
    _ = ∏ p ∈ T, g p := by
        rw [Finset.inter_comm]
        exact Finset.prod_inter_mul_prod_sdiff T S g

theorem prod_T : (3 / 2 : ℚ) * ∏ p ∈ T, g p < 2 := by
  simp only [T, g]
  norm_num [Finset.prod_insert]

theorem not_abundant (n : ℕ) (ho : Odd n) (h3 : 3 ∣ n) (hc : n.primeFactors.card = 10)
    (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n) (h11 : ¬ 11 ∣ n) (h13 : ¬ 13 ∣ n) (h17 : ¬ 17 ∣ n)
    (h19 : ¬ 19 ∣ n) : ¬ n.Abundant := by
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact absurd ho (by decide)
    · exact h
  have h2n : ¬ 2 ∣ n := by
    rcases ho with ⟨k, hk⟩
    omega
  have h3m : 3 ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_three, h3, hn0.ne'⟩
  set S := n.primeFactors.erase 3 with hSdef
  have hcS : S.card = 9 := by
    rw [hSdef, Finset.card_erase_of_mem h3m, hc]
  have hS : ∀ p ∈ S, p.Prime ∧ 23 ≤ p := by
    intro p hp
    have hp3 := Finset.ne_of_mem_erase hp
    have hp' := Finset.mem_of_mem_erase hp
    have hpp := Nat.prime_of_mem_primeFactors hp'
    have hdn : p ∣ n := Nat.dvd_of_mem_primeFactors hp'
    refine ⟨hpp, ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    interval_cases p <;> first
      | exact h2n hdn | exact hp3 rfl | exact h5 hdn | exact h7 hdn | exact h11 hdn
      | exact h13 hdn | exact h17 hdn | exact h19 hdn | exact absurd hpp (by norm_num)
  have h1 := sigma_bound n hn0
  have h2 := prod_bound _ hcS hS
  have hge : ∀ p ∈ n.primeFactors, 3 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    by_contra hlt
    rw [not_le] at hlt
    interval_cases p
    · exact absurd hpp (by norm_num)
    · exact absurd hpp (by norm_num)
    · exact h2n hdn
  have hposprod : (0 : ℚ) < ∏ p ∈ n.primeFactors, ((p : ℚ) - 1) :=
    Finset.prod_pos (fun p hp => by
      have : (3 : ℚ) ≤ p := by exact_mod_cast hge p hp
      linarith)
  have hq : ((∑ d ∈ n.divisors, d : ℕ) : ℚ) ≤ n * ∏ p ∈ n.primeFactors, g p := by
    have h1' : ((∑ d ∈ n.divisors, d : ℕ) : ℚ) * ∏ p ∈ n.primeFactors, ((p : ℚ) - 1)
        ≤ n * ∏ p ∈ n.primeFactors, (p : ℚ) := by
      have hcast : ∀ p ∈ n.primeFactors, ((p : ℚ) - 1) = ((p - 1 : ℕ) : ℚ) := fun p hp => by
        rw [Nat.cast_pred (Nat.prime_of_mem_primeFactors hp).pos]
      rw [Finset.prod_congr rfl hcast, ← Nat.cast_prod, ← Nat.cast_prod, ← Nat.cast_mul,
        ← Nat.cast_mul]
      exact Nat.cast_le.2 h1
    simp only [g, Finset.prod_div_distrib]
    rw [← mul_div_assoc, le_div_iff₀ hposprod]
    exact h1'
  have hsplit : ∏ p ∈ n.primeFactors, g p = g 3 * ∏ p ∈ S, g p := by
    rw [hSdef, Finset.mul_prod_erase _ _ h3m]
  have hg3 : g 3 = 3 / 2 := by norm_num [g]
  intro hab
  unfold Nat.Abundant at hab
  have hsum := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  have hgt : 2 * n < ∑ d ∈ n.divisors, d := by omega
  have hgtq : (2 : ℚ) * n < ((∑ d ∈ n.divisors, d : ℕ) : ℚ) := by exact_mod_cast hgt
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn0
  rw [hsplit, hg3] at hq
  have ha : (n : ℚ) * (3 / 2 * ∏ p ∈ S, g p) ≤ n * (3 / 2 * ∏ p ∈ T, g p) :=
    mul_le_mul_of_nonneg_left (by linarith) hnq.le
  have hb := mul_lt_mul_of_pos_left prod_T hnq
  linarith

end OMA.E470TenPrimesNineDiv
open OMA.E470TenPrimesNineDiv in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1.H1 := by
  intro n _ ho ha _ h3 hc _ _ h5 hs
  exact absurd ha (not_abundant n ho h3 hc h5 hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2)
