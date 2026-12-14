-- oeis-a167440.R1: T_5(x) = 16x^5 - 20x^3 + 5x at x = 2^(n-1) gives a(n) = 2^n (5 - 5*4^n + 16^n), roots 2, 8, 32.
import OMAReductions.R_oeis_a167440_R1
import Mathlib

open OMA.S_oeis_a167440 Polynomial

namespace OMA.P_a167440

theorem t5 (x : ℚ) : (Chebyshev.T ℚ 5).eval x = 16 * x ^ 5 - 20 * x ^ 3 + 5 * x := by
  have h2 := Chebyshev.T_add_two ℚ 0
  have h3 := Chebyshev.T_add_two ℚ 1
  have h4 := Chebyshev.T_add_two ℚ 2
  have h5 := Chebyshev.T_add_two ℚ 3
  norm_num at h2 h3 h4 h5
  rw [h5, h4, h3, h2]
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X, eval_one]
  ring

theorem closed (k : ℕ) : a (k + 1) = 2 ^ (k + 1) * (5 - 5 * 4 ^ (k + 1) + 16 ^ (k + 1)) := by
  unfold a gegenbauerC
  rw [show k + 1 - 1 = k by omega]
  push_cast
  rw [t5]
  have e4 : (4 : ℚ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e16 : (16 : ℚ) ^ k = (2 ^ k) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [pow_succ (4 : ℚ), pow_succ (16 : ℚ), e4, e16]
  ring

end OMA.P_a167440

theorem OMA.solution : OMA.R_oeis_a167440_R1.H1 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact OMA.P_a167440.closed k
