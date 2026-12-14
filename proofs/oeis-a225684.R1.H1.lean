import OMAReductions.R_oeis_a225684_R1
import Mathlib

namespace OeisA225684H1

theorem zmod2_odd_add (a b : ℕ) (ha : Odd a) (hb : Odd b) :
    ((a : ℕ) : ZMod 2) + ((b : ℕ) : ZMod 2) = 0 := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  have h2 : (2 : ZMod 2) = 0 := rfl
  push_cast
  linear_combination (x + y + 1 : ZMod 2) * h2

theorem two_dvd_sigma_of_odd {m : ℕ} (hm : Odd m) (hns : ¬ IsSquare m) :
    2 ∣ ∑ d ∈ m.divisors, d := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hns ⟨0, rfl⟩
  have hsum : ∑ d ∈ m.divisors, ((d : ℕ) : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun d _ => m / d) ?_ ?_ ?_ ?_
    · intro d hd
      have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
      exact zmod2_odd_add d (m / d) (Odd.of_dvd_nat hm hdm)
        (Odd.of_dvd_nat hm (Nat.div_dvd_of_dvd hdm))
    · intro d hd _ heq
      have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
      apply hns
      refine ⟨d, ?_⟩
      have h1 : m / d * d = m := Nat.div_mul_cancel hdm
      rw [heq] at h1
      exact h1.symm
    · intro d hd
      have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdm, hm0⟩
    · intro d hd
      have hdm : d ∣ m := (Nat.mem_divisors.mp hd).1
      exact Nat.div_div_self hdm hm0
  have hc : (((∑ d ∈ m.divisors, d : ℕ)) : ZMod 2) = 0 := by
    push_cast
    exact hsum
  exact (ZMod.natCast_eq_zero_iff _ _).mp hc

theorem geom_two (k : ℕ) : ∑ i ∈ Finset.range k, 2 ^ i + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem pow4_mod3 (j : ℕ) : 4 ^ j % 3 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ]
    omega

end OeisA225684H1

open OeisA225684H1 in
theorem OMA.solution : OMA.R_oeis_a225684_R1.H1 := by
  intro n hns he
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hns ⟨0, rfl⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn0
  have hcop : Nat.Coprime (2 ^ k) m := Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hm)
  rw [Nat.Coprime.sum_divisors_mul hcop, Nat.sum_divisors_prime_pow Nat.prime_two] at he
  have hG := geom_two (k + 1)
  by_cases hsq : IsSquare m
  · obtain ⟨u, hu⟩ := hsq
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · apply hns
      refine ⟨2 ^ j * u, ?_⟩
      rw [hu, hj, pow_add]
      ring
    · have h4 : 2 ^ (k + 1) = 4 ^ (j + 1) := by
        rw [hj, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, pow_mul]
        norm_num
      have hm3 := pow4_mod3 (j + 1)
      rw [← h4] at hm3
      obtain ⟨q, r, hr, hqr⟩ : ∃ q r, r < 3 ∧ u = 3 * q + r :=
        ⟨u / 3, u % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod u 3).symm⟩
      set G := ∑ i ∈ Finset.range (k + 1), 2 ^ i with hGdef
      set s := ∑ d ∈ m.divisors, d with hsdef
      have hG3 : G % 3 = 0 := by omega
      obtain ⟨g, hg⟩ : ∃ g, G = 3 * g := ⟨G / 3, by omega⟩
      have hP : 2 ^ (k + 1) = 3 * g + 1 := by omega
      have e1 : 3 * (g * s) = (3 * g + 1) * ((3 * q + r) * (3 * q + r)) + 1 := by
        rw [hg] at he
        calc 3 * (g * s) = 3 * g * s := by ring
          _ = 2 * (2 ^ k * m) + 1 := he
          _ = 2 ^ (k + 1) * m + 1 := by ring
          _ = (3 * g + 1) * ((3 * q + r) * (3 * q + r)) + 1 := by rw [hP, hu, hqr]
      have e2 : (3 * g + 1) * ((3 * q + r) * (3 * q + r)) + 1 =
          3 * (g * ((3 * q + r) * (3 * q + r)) + 3 * q * q + 2 * q * r) + (r * r + 1) := by
        ring
      rw [e2] at e1
      interval_cases r <;> omega
  · obtain ⟨c, hc⟩ := two_dvd_sigma_of_odd hm hsq
    rw [hc] at he
    have e : (∑ i ∈ Finset.range (k + 1), 2 ^ i) * (2 * c) =
        2 * ((∑ i ∈ Finset.range (k + 1), 2 ^ i) * c) := by ring
    omega
