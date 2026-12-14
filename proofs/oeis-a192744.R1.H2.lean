import OMAReductions.R_oeis_a192744_R1
import Mathlib

open Polynomial OMA.S_oeis_a192744

namespace OMA.P_a192744

/-- Coefficients `(u n, v n)` of the remainder `u n * X + v n` of `p n` modulo `X^2 - X - 1`. -/
def uv : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => ((uv n).1 + (uv n).2, (uv n).1 + ((n + 1).factorial : ℤ))

theorem key2 (n : ℕ) : ∃ Q : ℤ[X], p n = (X ^ 2 - X - 1) * Q + (C (uv n).1 * X + C (uv n).2) := by
  induction n with
  | zero => exact ⟨0, by simp [p, uv]⟩
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨X * Q + C (uv n).1, ?_⟩
    rw [p, hQ]
    simp only [uv, map_add]
    ring

theorem monic_q : (X ^ 2 - X - 1 : ℤ[X]).Monic := by
  have h : (X ^ 2 - X - 1 : ℤ[X]) = X ^ 2 - (X + 1) := by ring
  rw [h]
  apply monic_X_pow_sub
  rw [show (X + 1 : ℤ[X]) = C 1 * X + C 1 by simp]
  exact lt_of_le_of_lt degree_linear_le (by norm_num)

theorem deg_lin : (X + 1 : ℤ[X]).degree < 2 := by
  rw [show (X + 1 : ℤ[X]) = X + C 1 by simp, degree_X_add_C]
  exact WithBot.coe_lt_coe.mpr (by norm_num)

theorem deg_q : (X ^ 2 - X - 1 : ℤ[X]).degree = 2 := by
  have h : (X ^ 2 - X - 1 : ℤ[X]) = X ^ 2 - (X + 1) := by ring
  rw [h, degree_sub_eq_left_of_degree_lt]
  · rw [degree_X_pow]; rfl
  · rw [degree_X_pow]; exact_mod_cast deg_lin

theorem a_eq (n : ℕ) : a n = (uv n).2 := by
  obtain ⟨Q, hQ⟩ := key2 n
  have h := (div_modByMonic_unique (f := p n) Q (C (uv n).1 * X + C (uv n).2) monic_q
    ⟨by rw [hQ]; ring, by rw [deg_q]; exact lt_of_le_of_lt degree_linear_le (by norm_num)⟩).2
  unfold a
  rw [h]
  simp

theorem rec2 (m : ℕ) :
    a (m + 2) = a (m + 1) + a m + ((m : ℤ) + 1) * ((m + 1).factorial : ℤ) := by
  rw [a_eq, a_eq, a_eq]
  simp only [uv]
  push_cast [Nat.factorial_succ]
  ring

end OMA.P_a192744

open OMA.P_a192744 in
theorem OMA.solution : OMA.R_oeis_a192744_R1.H2 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    show m + 3 - 3 = m by omega]
  rw [show m + 3 = (m + 1) + 2 by omega, rec2 (m + 1), rec2 m]
  push_cast [Nat.factorial_succ]
  ring
