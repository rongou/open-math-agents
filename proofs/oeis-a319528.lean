import OMAStatements.S_oeis_a319528
import Mathlib

open ArithmeticFunction

theorem OMA.s7 (k : ℕ) : sigma 1 (7 ^ (k + 1)) = 7 * sigma 1 (7 ^ k) + 1 := by
  rw [sigma_one_apply_prime_pow (by norm_num), sigma_one_apply_prime_pow (by norm_num),
    Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ, mul_comm]

theorem OMA.solution : type_of% @OMA.S_oeis_a319528.main := by
  intro n hn
  have hm := isMultiplicative_sigma (k := 1)
  refine ⟨fun h h7 => ?_, fun h7 => by
    rw [hm.map_mul_of_coprime ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 h7),
      show sigma 1 7 = 8 by simpa using OMA.s7 0]⟩
  obtain ⟨e, m, hm7, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 7 (by norm_num)
  have hc : ∀ j, Nat.Coprime (7 ^ j) m := fun j =>
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 hm7).pow_left _
  obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by
    rcases e with _ | e <;> [exact absurd (by simpa using h7) hm7; omega]⟩
  rw [← mul_assoc, ← pow_succ', hm.map_mul_of_coprime (hc _), hm.map_mul_of_coprime (hc _), OMA.s7,
    OMA.s7] at h
  have : 0 < sigma 1 m := sigma_pos 1 m (by rintro rfl; simp at hm7)
  nlinarith [mul_pos this (sigma_pos 1 (7 ^ j) (by positivity))]
