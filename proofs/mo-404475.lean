import OMAStatements.S_mo_404475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_404475.main := by
  intro d
  have hs : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [hs, Finset.sum_pair (by norm_num)]
  have h1 : 2 * (Real.pi : ℂ) * Complex.I * (((1 : ℕ) : ℂ) ^ 2 / (2 * 2))
      = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h2 : 2 * (Real.pi : ℂ) * Complex.I * (((2 : ℕ) : ℂ) ^ 2 / (2 * 2))
      = 2 * Real.pi * Complex.I := by push_cast; ring
  rw [h1, h2, Complex.exp_two_pi_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast
  ring
