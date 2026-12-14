import OMAReductions.R_EulerBrick_perfect_euler_brick_existence_R1
import Mathlib

/-!
Step `EulerBrick.perfect_euler_brick_existence.R1.H2`: take `x = (t^2 - 1)/(2t)` and
`y = (s^2 - 1)/(2s)`. They are positive for `t, s > 1`, and `x^2 + 1 = ((t^2 + 1)/(2t))^2`,
`y^2 + 1 = ((s^2 + 1)/(2s))^2`; the other two squares are the hypotheses.
-/

theorem OMA.solution : OMA.R_EulerBrick_perfect_euler_brick_existence_R1.H2 := by
  intro t s ht hs h1 h2
  have ht0 : t ≠ 0 := (by linarith : (0:ℚ) < t).ne'
  have hs0 : s ≠ 0 := (by linarith : (0:ℚ) < s).ne'
  refine ⟨(t ^ 2 - 1) / (2 * t), (s ^ 2 - 1) / (2 * s), ?_, ?_, ?_, ?_, h1, h2⟩
  · apply div_pos <;> nlinarith
  · apply div_pos <;> nlinarith
  · exact ⟨(t ^ 2 + 1) / (2 * t), by field_simp; ring⟩
  · exact ⟨(s ^ 2 + 1) / (2 * s), by field_simp; ring⟩
