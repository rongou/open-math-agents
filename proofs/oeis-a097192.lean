import OMAStatements.S_oeis_a097192
import Mathlib

/-!
The cancellation step follows the upstream proof by @AlfredMelson.
The Euler operator sends the coefficient of X^m to m times itself,
including m = 0. This removes the separate initial-value argument.
-/

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a097192.main := by
  rintro G _ hG (_ | m) hn
  · omega
  have hd := congrArg (d⁄dX ℚ) hG
  have h27 : (d⁄dX ℚ) (27 : ℚ⟦X⟧) = 0 := (d⁄dX ℚ).map_natCast 27
  simp only [Derivation.leibniz, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul,
    map_sub, derivative_one, derivative_X, h27] at hd
  norm_num at hd
  have key : C (9 : ℚ) * d⁄dX ℚ G =
      C (216 : ℚ) * G + C (243 : ℚ) * (X * d⁄dX ℚ G) := by
    simp only [map_ofNat]
    linear_combination G * (1 - 27 * X) * hd -
      (9 * ((1 - 27 * X) * d⁄dX ℚ G - 24 * G)) * hG
  have euler : coeff m (X * d⁄dX ℚ G) = coeff m G * m := by
    cases m with
    | zero => simp
    | succ k => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ]
  have hc := congrArg (coeff m) key
  simp only [map_add, coeff_C_mul, euler, coeff_derivative] at hc
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  linarith
