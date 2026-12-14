import OMAStatements.S_oeis_a008909
import Mathlib

/-!
OEIS A008909. Eliminating the auxiliary series: `i * (X * G - 1) = -1` and `b * i = i - X` give
`b = 1 - X + X ^ 2 * G`, and the remaining three relations give
`(1 - G) * (b - X - X * b) = b - X`. Together this is a quadratic equation for `G`. With
`(1 - X) * A = X * (1 - X - G)` the series in the claim is `U = 2 X ^ 2 G - X ^ 2 - 2 X + 1`, and
`(1 - X) * (U ^ 2 - (X ^ 4 + 2 X ^ 2 - 4 X + 1))` is a multiple of that quadratic equation; the
factor `1 - X` is not a zero divisor.
-/

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a008909.main := by
  rintro G A ⟨_, a, h, b, i, _, _, _, _, c, d, e, f, g⟩ n
  simp only [map_ofNat]
  have j : b = 1 - X + X ^ 2 * G := by
    linear_combination (b - 1) * c - (X * G - 1) * d
  have k : (1 - G) * (b - X - X * b) = b - X := by
    linear_combination -(1 - G) * b * f + (b - X) * g + ((1 - G) * a - (1 - G)) * e
  rw [j] at k
  have l : (2 * X ^ 2 - 2 * X) * A - (2 * X ^ 3 - X ^ 2 + 2 * X - 1) =
      2 * X ^ 2 * G - X ^ 2 - 2 * X + 1 := by
    linear_combination (-2 * X) * n
  rw [l]
  have m : (1 - X : PowerSeries ℚ) ≠ 0 := by
    intro h
    have o := congrArg PowerSeries.constantCoeff h
    simp at o
  apply mul_left_cancel₀ m
  linear_combination (-4 * X ^ 2) * k

