import OMAStatements.S_oeis_a238549
import Mathlib

open Finset
open PowerSeries (C X coeff_C_mul coeff_X_pow coeff_mk coeff_mul_X_pow' mk)

namespace OMA.P_oeis_a238549

open OMA.S_oeis_a238549

lemma t_even (k : ℕ) : t (2 * k) = 2 ^ k := by
  unfold t
  rw [show (2 * ((2 * k : ℕ) : ℤ) - 1 + (-1) ^ (2 * k)) / 4 = k by simp; omega, Int.toNat_natCast]
  simp

lemma t_odd (k : ℕ) : t (2 * k + 1) = 4 * 2 ^ k := by
  unfold t
  rw [show (2 * ((2 * k + 1 : ℕ) : ℤ) - 1 + (-1) ^ (2 * k + 1)) / 4 = k by simp [pow_succ]; omega,
    Int.toNat_natCast, show (5 - 3 * (-1 : ℤ) ^ (2 * k + 1)) * 2 ^ k = (4 * 2 ^ k) * 2 by simp [pow_succ]; ring,
    Int.mul_ediv_cancel _ (by norm_num)]

lemma t_step (i : ℕ) : t (i + 2) = 2 * t i := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · rw [show 2 * k + 2 = 2 * (k + 1) by ring, t_even, t_even]; ring
  · rw [show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring, t_odd, t_odd]; ring

lemma a_succ (n : ℕ) : a (n + 1) = 1 + ∑ i ∈ range n, t i := by
  cases n <;> simp [a]

lemma rec (m : ℕ) : a (m + 4) = a (m + 3) + 2 * a (m + 2) - 2 * a (m + 1) := by
  rw [a_succ, a_succ, a_succ, a_succ, sum_range_succ _ (m + 2), sum_range_succ _ m, t_step]
  ring

end OMA.P_oeis_a238549

open OMA.S_oeis_a238549 OMA.P_oeis_a238549 in
theorem OMA.solution : type_of% @OMA.S_oeis_a238549.main := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    exact rec m
  · rw [show ∀ f : PowerSeries ℚ, f * ((X - 1) * (2 * X ^ 2 - 1))
        = f - f * X ^ 1 - C (2 : ℚ) * (f * X ^ 2) + C (2 : ℚ) * (f * X ^ 3) by
          intro f; rw [show C (2 : ℚ) = 2 from rfl]; ring,
      show (X : PowerSeries ℚ) * (2 * X ^ 2 + X + 1) = C (2 : ℚ) * X ^ 3 + X ^ 2 + X ^ 1 by
          rw [show C (2 : ℚ) = 2 from rfl]; ring]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
    rcases n with _ | _ | _ | _ | m
    iterate 4 · simp [a, t, sum_range_succ] <;> norm_num
    simp [Nat.reduceSubDiff, show (a (m + 4) : ℚ) = a (m + 3) + 2 * a (m + 2) - 2 * a (m + 1) by
      exact_mod_cast rec m]
    ring
