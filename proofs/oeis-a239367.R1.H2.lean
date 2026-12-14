-- oeis-a239367.R1: 108 b(m) = 36m^2 + 48m + 8 + 27*2^m + 19*(-2)^m for m >= 1 (induction), hence 27 a(n) = 4^n + 36n^2 - 12n - 1.
import OMAReductions.R_oeis_a239367_R1
import Mathlib

open OMA.S_oeis_a239367

namespace OMA.P_a239367

theorem bc (m : ℕ) : 108 * b (m + 1) = 36 * ((m : ℤ) + 1) ^ 2 + 48 * ((m : ℤ) + 1) + 8 +
    27 * 2 ^ (m + 1) + 19 * (-2) ^ (m + 1) := by
  induction m with
  | zero => norm_num [b]
  | succ m ih =>
    have e : b (m + 2) = ((m : ℤ) + 2) ^ 2 + 2 ^ (m + 1) - 2 * b (m + 1) := rfl
    rw [show m + 1 + 1 = m + 2 by ring, e]
    push_cast
    linear_combination (-2 : ℤ) * ih

theorem ac (k : ℕ) : 27 * a (k + 1) = -1 + 4 ^ (k + 1) - 12 * ((k : ℤ) + 1) + 36 * ((k : ℤ) + 1) ^ 2 := by
  have h := bc (2 * k)
  have h1 : (2 : ℤ) ^ (2 * k + 1) = 2 * 4 ^ k := by rw [pow_succ, pow_mul]; norm_num; ring
  have h2 : (-2 : ℤ) ^ (2 * k + 1) = -2 * 4 ^ k := by rw [pow_succ, pow_mul]; norm_num; ring
  have ha : a (k + 1) = b (2 * k + 1) := by unfold a; congr 1
  rw [h1, h2] at h
  rw [ha]
  push_cast at h
  have : 4 * (27 * b (2 * k + 1)) = 4 * (-1 + 4 ^ (k + 1) - 12 * ((k : ℤ) + 1) + 36 * ((k : ℤ) + 1) ^ 2) := by
    linear_combination h
  linarith

end OMA.P_a239367

theorem OMA.solution : OMA.R_oeis_a239367_R1.H2 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  rw [show k + 6 - 1 = k + 4 + 1 by omega, show k + 6 - 2 = k + 3 + 1 by omega,
    show k + 6 - 3 = k + 2 + 1 by omega, show k + 6 - 4 = k + 1 + 1 by omega,
    show k + 6 - 5 = k + 1 by omega, show k + 6 = k + 5 + 1 by omega]
  have e5 := OMA.P_a239367.ac (k + 5)
  have e4 := OMA.P_a239367.ac (k + 4)
  have e3 := OMA.P_a239367.ac (k + 3)
  have e2 := OMA.P_a239367.ac (k + 2)
  have e1 := OMA.P_a239367.ac (k + 1)
  have e0 := OMA.P_a239367.ac k
  push_cast at e5 e4 e3 e2 e1 e0
  have : 27 * a (k + 5 + 1) = 27 * (6 * a (k + 4 + 1) - 8 * a (k + 3 + 1) - 2 * a (k + 2 + 1) +
      9 * a (k + 1 + 1) - 4 * a (k + 1)) := by
    linear_combination e5 - 6 * e4 + 8 * e3 + 2 * e2 - 9 * e1 + 4 * e0
  linarith
