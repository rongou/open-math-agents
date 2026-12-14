import OMAStatements.S_oeis_a345135

/-! Proof of OMA.S_oeis_a345135.main (Hanna g.f. for A345135). -/

namespace OMA.S_oeis_a345135

open PowerSeries

open Finset

theorem coeff_onePlusX_pow (N j : ℕ) : coeff j ((1 + X : PowerSeries ℤ) ^ N) = N.choose j := by
  simpa [← Polynomial.coeff_coe] using Polynomial.coeff_one_add_X_pow ℤ N j

theorem coeff_term (n m : ℕ) : coeff n (X ^ (2 ^ m) * ((1 + X) ^ (2 ^ m) - 1) : PowerSeries ℤ) =
    if 2 ^ m < n then ((2 ^ m).choose (n - 2 ^ m) : ℤ) else 0 := by
  rw [coeff_X_pow_mul']
  split_ifs with h1 h2 h2
  · rw [map_sub, coeff_onePlusX_pow, coeff_one, if_neg (by omega), sub_zero]
  · have : n = 2 ^ m := by omega
    subst this; rw [Nat.sub_self, map_sub, coeff_onePlusX_pow, coeff_one, if_pos rfl]; simp
  · omega
  · rfl

end OMA.S_oeis_a345135

open OMA.S_oeis_a345135 PowerSeries Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a345135.main := by
  intro n
  rw [map_add, map_add, map_sum]
  simp only [coeff_term]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · simp [a]
    · simp [a, coeff_one, coeff_X]
  · set M := Nat.log 2 (n - 1)
    have h1 : 2 ^ M ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
    have h2 : n - 1 < 2 ^ (M + 1) := Nat.lt_pow_succ_log_self (by omega) _
    have hMn : M < n + 1 := by have : M < 2 ^ M := Nat.lt_two_pow_self; omega
    rw [sum_eq_single M]
    · rw [if_pos (by omega), coeff_one, if_neg (by omega), coeff_X, if_neg (by omega)]
      simp only [zero_add, a, if_neg (show n ≠ 0 by omega)]
      by_cases hp : n = 2 ^ (M + 1)
      · have hl : Nat.log 2 n = M + 1 := by rw [hp, Nat.log_pow (by omega)]
        rw [hl, ← hp, Nat.sub_self, Nat.choose_zero_right, show n - 2 ^ M = 2 ^ M by rw [hp, pow_succ]; omega, Nat.choose_self]
      · rw [Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega : n < 2 ^ (M + 1))]
    · intro m _ hm
      rcases Nat.lt_or_gt_of_ne hm with h | h
      · have : 2 ^ (m + 1) ≤ 2 ^ M := Nat.pow_le_pow_right two_pos h
        rw [pow_succ] at this
        simp [Nat.choose_eq_zero_of_lt (by omega : 2 ^ m < n - 2 ^ m)]
      · have : 2 ^ (M + 1) ≤ 2 ^ m := Nat.pow_le_pow_right two_pos h
        rw [if_neg (by omega)]
    · exact fun h => (h (mem_range.2 hMn)).elim
