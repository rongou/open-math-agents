import OMAStatements.S_mo_48394
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_48394.main := by
  have a : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have k (x y : ℝ) : (1 + √5) / 2 * ((3 + √5) / 2 * (x ^ 2 + y ^ 2) - ((x + y) ^ 2 + y ^ 2)) =
      ((1 + √5) / 2 * x - y) ^ 2 := by linear_combination y ^ 2 / 4 * a
  refine ⟨fun x y => by nlinarith [k x y, sq_nonneg ((1 + √5) / 2 * x - y), Real.sqrt_nonneg 5],
    ⟨1, (1 + √5) / 2, by positivity, by linear_combination -(1 + √5) / 8 * a⟩, fun a b h => ?_⟩
  have e := pow_eq_zero_iff two_ne_zero |>.1 ((k a b).symm.trans (by simp [h]))
  rcases eq_or_ne a 0 with rfl | c
  · exact ⟨rfl, by simpa using e⟩
  · exact (Real.goldenRatio_irrational.mul_intCast c |>.ne_int b (sub_eq_zero.1 e)).elim
