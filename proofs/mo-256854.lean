import OMAStatements.S_mo_256854
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_256854.main := by
  intro x y h
  have hq : (3 * y) ^ 2 = ((9*x^5 - 54*x^3 + 2*x^2 - 27*x : ℤ) : ℚ) := by
    rw [mul_pow, h]; push_cast; ring
  have hden : (3 * y).den = 1 := by
    have := congrArg Rat.den hq
    rw [Rat.den_pow, Rat.den_intCast] at this
    simpa using this
  have hnum : ((3 * y).num : ℚ) = 3 * y := Rat.coe_int_num_of_den_eq_one hden
  have hz : (3 * y).num ^ 2 = 9*x^5 - 54*x^3 + 2*x^2 - 27*x := by
    have : ((3 * y).num : ℚ) ^ 2 = ((9*x^5 - 54*x^3 + 2*x^2 - 27*x : ℤ) : ℚ) := by rw [hnum]; exact hq
    exact_mod_cast this
  have h3 := congrArg (Int.cast : ℤ → ZMod 3) hz
  push_cast at h3
  have key : ∀ a b : ZMod 3, a ^ 2 = 9*b^5 - 54*b^3 + 2*b^2 - 27*b → b = 0 := by decide
  have := key _ _ h3
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).mp this
