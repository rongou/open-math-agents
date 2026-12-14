-- oeis-a133710.R1: unfolding T gives a(m) = C(m+6,6) - 6 C(m+2,2) + 11, a degree-6 polynomial in m; the order-7
-- recurrence / (1-x)^7 g.f. follow (7th difference vanishes).
import OMAReductions.R_oeis_a133710_R1
import Mathlib

open OMA.S_oeis_a133710 PowerSeries

namespace OMA.P_a133710

theorem T1 (m : ℕ) : T m 1 = 1 := by
  rw [T]; simp

theorem T2 (m : ℕ) : T m 2 = ((m + 2).choose 2 : ℤ) - 3 := by
  rw [T]
  simp [Finset.sum_range_succ, Fin.sum_univ_two, T1, Nat.stirlingSecond]
  rw [show 4 + m - 2 = m + 2 by omega, Nat.choose_symm_add]
  ring

theorem T3 (m : ℕ) : T m 3 = ((m + 6).choose 6 : ℤ) - 6 * ((m + 2).choose 2 : ℤ) + 11 := by
  rw [T]
  simp [Finset.sum_range_succ, Fin.sum_univ_three, T1, T2, Nat.stirlingSecond]
  rw [show 8 + m - 2 = m + 6 by omega, show 4 + m - 2 = m + 2 by omega, Nat.choose_symm_add,
    Nat.choose_symm_add]
  ring

theorem c6 (m : ℕ) : 720 * ((m + 6).choose 6 : ℤ) = (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (m + 6) 6
  simp [Nat.descFactorial_succ, Nat.factorial] at h
  have h' := congrArg (fun x : ℕ => (x : ℤ)) h
  push_cast at h'
  linarith

theorem c2 (m : ℕ) : 2 * ((m + 2).choose 2 : ℤ) = (m + 1) * (m + 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 2
  simp [Nat.descFactorial_succ, Nat.factorial] at h
  have h' := congrArg (fun x : ℕ => (x : ℤ)) h
  push_cast at h'
  linarith

theorem ac (m : ℕ) : 720 * a m = (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6) -
    2160 * ((m : ℤ) + 1) * (m + 2) + 7920 := by
  unfold a; rw [T3]; linear_combination c6 m - 2160 * c2 m

end OMA.P_a133710

theorem OMA.solution : OMA.R_oeis_a133710_R1.H2 := by
  have v1 : (a 1 : ℚ) = 0 := by have h := OMA.P_a133710.ac 1; norm_num at h; exact_mod_cast (by linarith : a 1 = 0)
  have v2 : (a 2 : ℚ) = 3 := by have h := OMA.P_a133710.ac 2; norm_num at h; exact_mod_cast (by linarith : a 2 = 3)
  have v3 : (a 3 : ℚ) = 35 := by have h := OMA.P_a133710.ac 3; norm_num at h; exact_mod_cast (by linarith : a 3 = 35)
  have v4 : (a 4 : ℚ) = 131 := by have h := OMA.P_a133710.ac 4; norm_num at h; exact_mod_cast (by linarith : a 4 = 131)
  have v5 : (a 5 : ℚ) = 347 := by have h := OMA.P_a133710.ac 5; norm_num at h; exact_mod_cast (by linarith : a 5 = 347)
  have v6 : (a 6 : ℚ) = 767 := by have h := OMA.P_a133710.ac 6; norm_num at h; exact_mod_cast (by linarith : a 6 = 767)
  have v7 : (a 7 : ℚ) = 1511 := by have h := OMA.P_a133710.ac 7; norm_num at h; exact_mod_cast (by linarith : a 7 = 1511)
  have hL : ((1 : ℚ⟦X⟧) - X) ^ 7 = 1 - X ^ 1 * C (7 : ℚ) + X ^ 2 * C (21 : ℚ) - X ^ 3 * C (35 : ℚ) +
      X ^ 4 * C (35 : ℚ) - X ^ 5 * C (21 : ℚ) + X ^ 6 * C (7 : ℚ) - X ^ 7 * C (1 : ℚ) := by
    simp only [map_ofNat, map_one]; ring
  have hR : (X : ℚ⟦X⟧) ^ 2 * (3 + 14 * X - 51 * X ^ 2 + 60 * X ^ 3 - 31 * X ^ 4 + 6 * X ^ 5) =
      X ^ 2 * C (3 : ℚ) + X ^ 3 * C (14 : ℚ) - X ^ 4 * C (51 : ℚ) + X ^ 5 * C (60 : ℚ) -
        X ^ 6 * C (31 : ℚ) + X ^ 7 * C (6 : ℚ) := by
    simp only [map_ofNat]; ring
  unfold OMA.R_oeis_a133710_R1.H2
  rw [hL, hR]
  ext n
  simp only [mul_add, mul_sub, mul_one, ← mul_assoc, map_add, map_sub, coeff_mul_C, coeff_mul_X_pow',
    coeff_mk, coeff_X_pow]
  rcases (show n ≤ 7 ∨ 8 ≤ n by omega) with h | h
  · interval_cases n <;> simp [v1, v2, v3, v4, v5, v6, v7] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    simp only [if_pos (show 1 ≤ m + 8 by omega), if_pos (show 2 ≤ m + 8 by omega),
      if_pos (show 3 ≤ m + 8 by omega), if_pos (show 4 ≤ m + 8 by omega),
      if_pos (show 5 ≤ m + 8 by omega), if_pos (show 6 ≤ m + 8 by omega),
      if_pos (show 7 ≤ m + 8 by omega),
      if_neg (show m + 8 ≠ 2 by omega), if_neg (show m + 8 ≠ 3 by omega), if_neg (show m + 8 ≠ 4 by omega),
      if_neg (show m + 8 ≠ 5 by omega), if_neg (show m + 8 ≠ 6 by omega), if_neg (show m + 8 ≠ 7 by omega),
      if_neg (show m + 8 ≠ 0 by omega), if_neg (show m + 8 - 1 ≠ 0 by omega),
      if_neg (show m + 8 - 2 ≠ 0 by omega), if_neg (show m + 8 - 3 ≠ 0 by omega),
      if_neg (show m + 8 - 4 ≠ 0 by omega), if_neg (show m + 8 - 5 ≠ 0 by omega),
      if_neg (show m + 8 - 6 ≠ 0 by omega), if_neg (show m + 8 - 7 ≠ 0 by omega)]
    rw [show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega,
      show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega,
      show m + 8 - 7 = m + 1 by omega]
    have e0 := OMA.P_a133710.ac (m + 8)
    have e1 := OMA.P_a133710.ac (m + 7)
    have e2 := OMA.P_a133710.ac (m + 6)
    have e3 := OMA.P_a133710.ac (m + 5)
    have e4 := OMA.P_a133710.ac (m + 4)
    have e5 := OMA.P_a133710.ac (m + 3)
    have e6 := OMA.P_a133710.ac (m + 2)
    have e7 := OMA.P_a133710.ac (m + 1)
    have z : (720 : ℤ) * (a (m + 8) - 7 * a (m + 7) + 21 * a (m + 6) - 35 * a (m + 5) + 35 * a (m + 4) -
        21 * a (m + 3) + 7 * a (m + 2) - a (m + 1)) = 0 := by
      push_cast at e0 e1 e2 e3 e4 e5 e6 e7
      linear_combination e0 - 7 * e1 + 21 * e2 - 35 * e3 + 35 * e4 - 21 * e5 + 7 * e6 - e7
    have z' : a (m + 8) - 7 * a (m + 7) + 21 * a (m + 6) - 35 * a (m + 5) + 35 * a (m + 4) -
        21 * a (m + 3) + 7 * a (m + 2) - a (m + 1) = 0 := by linarith
    have z'' := congrArg (fun z : ℤ => (z : ℚ)) z'
    push_cast at z''
    linarith
