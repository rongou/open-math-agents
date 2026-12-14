import OMAStatements.S_mo_390369
import Mathlib

/-!
Take `f = X ^ 3` and `n = 1`. A divisor of degree 2 cannot divide a nonzero polynomial of degree
at most 1, `X ^ 2 - s` is never divisible by `X ^ 3` (its coefficient of degree 2 is 1), and
`X ^ 3` divides `(p - p(0)) ^ 3`.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_390369.main := by
  refine ⟨X ^ 3, 1, monic_X_pow 3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [natDegree_X_pow]
    norm_num
  · rw [natDegree_X_pow]
    decide
  · intro g _ hg hdeg s hs hgs
    rw [natDegree_X_pow] at hdeg
    by_cases h0 : s = 0
    · rw [h0]
      exact dvd_zero _
    · have := natDegree_le_of_dvd hgs h0
      omega
  · refine ⟨X ^ 2, fun s hs hdvd => ?_⟩
    rw [X_pow_dvd_iff] at hdvd
    have h2 := hdvd 2 (by norm_num)
    rw [coeff_sub, coeff_X_pow, coeff_eq_zero_of_natDegree_lt (by omega)] at h2
    simp at h2
  · intro p
    refine ⟨C (p.coeff 0), by rw [natDegree_C]; exact zero_le_one, 3, pow_dvd_pow_of_dvd ?_ 3⟩
    rw [X_dvd_iff, coeff_sub, coeff_C_zero, sub_self]
