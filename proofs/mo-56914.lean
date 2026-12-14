import OMAStatements.S_mo_56914
import Mathlib

open OMA.S_mo_56914

theorem OMA.solution : type_of% @OMA.S_mo_56914.main := by
  intro x y z hx hy hz h1 h2 h3
  obtain ⟨p, b⟩ : ∃ p : ℝ, p = (z ^ 2 - x ^ 2 - y ^ 2) / (3 * x) := ⟨_, rfl⟩
  have a : 3 * x * p = z ^ 2 - x ^ 2 - y ^ 2 := by rw [b]; field_simp
  have c : 0 < 4 / 9 * y ^ 2 - p ^ 2 := by
    have e : 4 / 9 * y ^ 2 - p ^ 2 = ((x + y) ^ 2 - z ^ 2) * (z ^ 2 - (x - y) ^ 2) / (9 * x ^ 2) := by
      rw [b]; field_simp; ring
    rw [e]
    have d : 0 < (x + y) ^ 2 - z ^ 2 := by nlinarith
    have f : 0 < z ^ 2 - (x - y) ^ 2 := by nlinarith
    positivity
  obtain ⟨q, g⟩ : ∃ q : ℝ, q = Real.sqrt (4 / 9 * y ^ 2 - p ^ 2) := ⟨_, rfl⟩
  have k : q ^ 2 = 4 / 9 * y ^ 2 - p ^ 2 := by rw [g]; exact Real.sq_sqrt c.le
  have l : 0 < q := by rw [g]; exact Real.sqrt_pos.mpr c
  refine ⟨(2 * x / 3, 0), (p, q), (-(2 * x / 3) - p, -q), ?_, ?_, ?_, ?_⟩
  · dsimp only
    nlinarith [mul_pos hx l]
  · dsimp only
    rw [show (2 * x / 3 - (p + (-(2 * x / 3) - p)) / 2) ^ 2 + (0 - (q + -q) / 2) ^ 2 = x ^ 2 by ring]
    exact Real.sqrt_sq hx.le
  · dsimp only
    rw [show (p - (2 * x / 3 + (-(2 * x / 3) - p)) / 2) ^ 2 + (q - (0 + -q) / 2) ^ 2 = y ^ 2 by
      linear_combination (9 / 4) * k]
    exact Real.sqrt_sq hy.le
  · dsimp only
    rw [show (-(2 * x / 3) - p - (2 * x / 3 + p) / 2) ^ 2 + (-q - (0 + q) / 2) ^ 2 = z ^ 2 by
      linear_combination (9 / 4) * k + a]
    exact Real.sqrt_sq hz.le
