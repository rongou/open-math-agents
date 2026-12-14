import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2
import Mathlib
namespace OMA.E470SevenPrimesNoSmall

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

def T : Finset ℕ := {11, 13, 17, 19, 23, 29}

theorem prod_bound (S : Finset ℕ) (hc : S.card = 6) (hS : ∀ p ∈ S, p.Prime ∧ 11 ≤ p) :
    ∏ p ∈ S, g p ≤ ∏ p ∈ T, g p := by
  have hpos : ∀ p : ℕ, 11 ≤ p → 0 ≤ g p := by
    intro p hp
    have : (11 : ℚ) ≤ p := by exact_mod_cast hp
    exact div_nonneg (by linarith) (by linarith)
  have hB : ∀ p ∈ S \ T, g p ≤ 29 / 28 := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    obtain ⟨hpp, h13⟩ := hS p hp.1
    have h43 : 29 ≤ p := by
      by_contra hlt
      rw [not_le] at hlt
      have hT := hp.2
      interval_cases p <;> first | exact hT (by decide) | exact absurd hpp (by norm_num)
    have : (29 : ℚ) ≤ p := by exact_mod_cast h43
    rw [g, div_le_iff₀ (by linarith)]
    linarith
  have hD : ∀ p ∈ T \ S, (29 / 28 : ℚ) ≤ g p := by
    intro p hp
    have hp' := (Finset.mem_sdiff.1 hp).1
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [g]
  have hcard : (S \ T).card = (T \ S).card :=
    Finset.card_sdiff_comm (by rw [hc]; rfl)
  calc ∏ p ∈ S, g p = (∏ p ∈ S ∩ T, g p) * ∏ p ∈ S \ T, g p :=
        (Finset.prod_inter_mul_prod_sdiff S T g).symm
    _ ≤ (∏ p ∈ S ∩ T, g p) * ∏ _p ∈ S \ T, (29 / 28 : ℚ) := by
        apply mul_le_mul_of_nonneg_left
        · exact Finset.prod_le_prod (fun p hp => hpos p (hS p (Finset.mem_sdiff.1 hp).1).2) hB
        · exact Finset.prod_nonneg (fun p hp => hpos p (hS p (Finset.mem_inter.1 hp).1).2)
    _ = (∏ p ∈ S ∩ T, g p) * ∏ _p ∈ T \ S, (29 / 28 : ℚ) := by
        rw [Finset.prod_const, Finset.prod_const, hcard]
    _ ≤ (∏ p ∈ S ∩ T, g p) * ∏ p ∈ T \ S, g p := by
        apply mul_le_mul_of_nonneg_left
        · exact Finset.prod_le_prod (fun p _ => by norm_num) hD
        · exact Finset.prod_nonneg (fun p hp => hpos p (hS p (Finset.mem_inter.1 hp).1).2)
    _ = ∏ p ∈ T, g p := by
        rw [Finset.inter_comm]
        exact Finset.prod_inter_mul_prod_sdiff T S g

theorem prod_T : ∏ p ∈ T, g p < 3 / 2 := by
  simp only [T, g]
  norm_num [Finset.prod_insert]

theorem not_abundant (n : ℕ) (ho : Odd n) (h3 : 3 ∣ n) (hc : n.primeFactors.card = 7)
    (h9 : ¬ 9 ∣ n) (h5 : ¬ 5 ∣ n) (h7 : ¬ 7 ∣ n) : ¬ n.Abundant := by
  obtain ⟨m, rfl⟩ := h3
  have hm3 : ¬ 3 ∣ m := fun h => h9 (by obtain ⟨k, rfl⟩ := h; exact ⟨k, by ring⟩)
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h] at hm3
    · exact h
  have hcop : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hm3
  have h3n : 3 ∉ m.primeFactors := fun h => hm3 (Nat.dvd_of_mem_primeFactors h)
  have hpf : (3 * m).primeFactors = insert 3 m.primeFactors := by
    rw [Nat.primeFactors_mul (by norm_num) hm0.ne', Nat.Prime.primeFactors Nat.prime_three]
    rfl
  have hc9 : m.primeFactors.card = 6 := by
    rw [hpf, Finset.card_insert_of_notMem h3n] at hc
    omega
  have h2n : ¬ 2 ∣ 3 * m := by
    rcases ho with ⟨k, hk⟩
    omega
  have hS : ∀ p ∈ m.primeFactors, p.Prime ∧ 11 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    refine ⟨hpp, ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have hdn : p ∣ 3 * m := Dvd.dvd.mul_left hpd 3
    interval_cases p <;> first
      | exact h2n hdn | exact hm3 hpd | exact h5 hdn
      | exact h7 hdn | exact absurd hpp (by norm_num)
  have hsig : ∑ d ∈ (3 * m).divisors, d = 4 * ∑ d ∈ m.divisors, d := by
    rw [Nat.Coprime.sum_divisors_mul hcop]
    have : ∑ d ∈ Nat.divisors 3, d = 4 := by decide
    rw [this]
  have h1 := sigma_bound m hm0
  have h2 := prod_bound _ hc9 hS
  have hposprod : (0 : ℚ) < ∏ p ∈ m.primeFactors, ((p : ℚ) - 1) :=
    Finset.prod_pos (fun p hp => by
      have := (hS p hp).2
      have : (11 : ℚ) ≤ p := by exact_mod_cast this
      linarith)
  have hq : ((∑ d ∈ m.divisors, d : ℕ) : ℚ) ≤ m * ∏ p ∈ m.primeFactors, g p := by
    have h1' : ((∑ d ∈ m.divisors, d : ℕ) : ℚ) * ∏ p ∈ m.primeFactors, ((p : ℚ) - 1)
        ≤ m * ∏ p ∈ m.primeFactors, (p : ℚ) := by
      have hcast : ∀ p ∈ m.primeFactors, ((p : ℚ) - 1) = ((p - 1 : ℕ) : ℚ) := fun p hp => by
        rw [Nat.cast_pred (hS p hp).1.pos]
      rw [Finset.prod_congr rfl hcast, ← Nat.cast_prod, ← Nat.cast_prod, ← Nat.cast_mul,
        ← Nat.cast_mul]
      exact Nat.cast_le.2 h1
    simp only [g, Finset.prod_div_distrib]
    rw [← mul_div_assoc, le_div_iff₀ hposprod]
    exact h1'
  intro hab
  unfold Nat.Abundant at hab
  have hsum := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := 3 * m)
  have hgt : 6 * m < 4 * ∑ d ∈ m.divisors, d := by
    rw [← hsig]
    omega
  have hgtq : (6 : ℚ) * m < 4 * ((∑ d ∈ m.divisors, d : ℕ) : ℚ) := by exact_mod_cast hgt
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm0
  have ha := mul_le_mul_of_nonneg_left h2 hmq.le
  have hb := mul_lt_mul_of_pos_left prod_T hmq
  linarith

end OMA.E470SevenPrimesNoSmall
open OMA.E470SevenPrimesNoSmall in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2.H2 := by
  intro n _ ho ha _ h3 hc hf h5 h7
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd ho (by decide)
  have h9 : ¬ 9 ∣ n := by
    intro h
    have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hn0 (k := 2)).1 (by simpa using h)
    omega
  exact absurd ha (not_abundant n ho h3 hc h9 h5 h7)
