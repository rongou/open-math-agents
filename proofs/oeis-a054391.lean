import OMAStatements.S_oeis_a054391
import Mathlib

open OMA.S_oeis_a054391

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a054391.main := by
  intro Sq A M B g h i j k
  have a : (2 : PowerSeries ℚ) * X ^ 2 ≠ 0 := by
    have b : (2 : PowerSeries ℚ) ≠ 0 := by
      intro h
      have l := congrArg PowerSeries.constantCoeff h
      rw [map_ofNat, map_zero] at l
      norm_num at l
    exact mul_ne_zero b (pow_ne_zero _ PowerSeries.X_ne_zero)
  have c : D Sq ≠ 0 := by
    intro h
    rw [h] at i
    apply a
    linear_combination i
  have d : (1 - 2 * X - X ^ 2 * M : PowerSeries ℚ) ≠ 0 := by
    intro h
    rw [h] at k
    simp at k
  have e : (2 * X ^ 2 * M - 1 + X - Sq) * (2 * X ^ 2 * M - 1 + X + Sq) = 0 := by
    linear_combination (-4 * X ^ 2) * j - h
  have f : 2 * X ^ 2 * M - 1 + X + Sq = 0 := by
    rcases mul_eq_zero.1 e with h | h
    · have m := congrArg PowerSeries.constantCoeff h
      simp [g] at m
      norm_num at m
    · exact h
  unfold D at c i
  constructor
  · apply mul_left_cancel₀ c
    apply mul_right_cancel₀ d
    linear_combination ((1 - X - X ^ 2 * B) * (1 - 2 * X - X ^ 2 * M)) * i
      - ((2 * X ^ 2 - 3 * X + 1 - Sq) - 2 * X ^ 2) * X ^ 2 * k
      + (X - X ^ 2 - X ^ 3 * M) * f + (-2 * X ^ 3) * j
  · apply mul_left_cancel₀ c
    linear_combination (1 - X * M - (X * M) ^ 3) * i
      + (X * M) * f + (2 * X ^ 2 - 2 * X ^ 3 * M) * j

