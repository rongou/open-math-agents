import OMAStatements.S_mse_5049175

namespace OMA.R_mse_5049175_R2

open Polynomial OMA.S_mse_5049175

theorem value_nat (degree point : ℕ) : (f degree).eval (point : ℚ) =
    ∑ index ∈ Finset.range (point + 1), (index : ℚ) ^ degree := by
  have formula := Polynomial.sum_range_pow_eq_bernoulli_sub (point + 1) degree
  simp only [Nat.cast_add, Nat.cast_one, Nat.succ_eq_add_one] at formula
  simp only [f, eval_smul, eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_C,
    Polynomial.bernoulli_eval_zero, smul_eq_mul]
  rw [← formula]
  field_simp

theorem value_one {degree : ℕ} (positive : 0 < degree) : (f degree).eval 1 = 1 := by
  simpa [Finset.sum_range_succ, positive.ne'] using value_nat degree 1

theorem value_two {degree : ℕ} (positive : 0 < degree) : (f degree).eval 2 = 1 + (2 : ℚ) ^ degree := by
  simpa [Finset.sum_range_succ, positive.ne'] using value_nat degree 2

theorem by_difference {degree : ℕ} (pos : 0 < degree) (candidate : ℚ[X]) (zero : candidate.eval 0 = 0)
    (step : ∀ point : ℚ, candidate.eval (point + 1) = candidate.eval point + (point + 1) ^ degree) : f degree = candidate := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
  rintro _ ⟨point, rfl⟩
  change (f degree).eval (point : ℚ) = candidate.eval (point : ℚ)
  rw [value_nat]
  induction point with
  | zero => simp [zero, pos.ne']
  | succ point induction =>
    rw [Finset.sum_range_succ, induction, Nat.cast_succ, step]

theorem degree_formula (number : ℕ) : (f number).natDegree = number + 1 := by
  have bdeg (index : ℕ) : (Polynomial.bernoulli index).natDegree = index := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun other greater => by simp [Polynomial.coeff_bernoulli, greater.not_ge])
    · apply Polynomial.le_natDegree_of_ne_zero
      simp [Polynomial.coeff_bernoulli]
  rw [f, Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul (by positivity), Polynomial.natDegree_sub_C,
    Polynomial.natDegree_comp, bdeg]
  have shifted : ((X : ℚ[X]) + 1).natDegree = 1 := by simpa only [map_one] using Polynomial.natDegree_X_add_C (1 : ℚ)
  simp [shifted]

theorem quotient_values {degree base : ℕ} (positive : 0 < degree) (basePos : 0 < base) {factor : ℚ[X]}
    (decomposition : f degree = f base * factor) : factor.eval 1 = 1 ∧
      (1 + (2 : ℚ) ^ base) * factor.eval 2 = 1 + (2 : ℚ) ^ degree := by
  have first := congrArg (Polynomial.eval 1) decomposition
  have second := congrArg (Polynomial.eval 2) decomposition
  simp only [eval_mul, value_one positive, value_one basePos, one_mul] at first
  simp only [eval_mul, value_two positive, value_two basePos] at second
  exact ⟨first.symm, second.symm⟩

theorem associated_normalized {left right : ℚ[X]} (hl : left.eval 1 = 1) (hr : right.eval 1 = 1)
    (same : Associated left right) : left = right := by
  obtain ⟨unit, equal⟩ := same
  obtain ⟨constant, _, constantEq⟩ := Polynomial.isUnit_iff.mp unit.isUnit
  rw [← constantEq] at equal
  have value := congrArg (Polynomial.eval 1) equal
  simp only [eval_mul, hl, hr, eval_C, one_mul] at value
  simpa [value] using equal

theorem same_base_separates {left right base : ℕ} (hl : 0 < left) (hr : 0 < right) (hb : 0 < base)
    {first second : ℚ[X]} (leftEq : f left = f base * first) (rightEq : f right = f base * second)
    (same : Associated first second) : left = right := by
  obtain ⟨oneLeft, twoLeft⟩ := quotient_values hl hb leftEq
  obtain ⟨oneRight, twoRight⟩ := quotient_values hr hb rightEq
  rw [associated_normalized oneLeft oneRight same] at twoLeft
  apply (pow_right_injective₀ (by norm_num : 0 < (2 : ℚ)) (by norm_num))
  exact add_left_cancel (twoLeft.symm.trans twoRight)

theorem mixed_separates {left right : ℕ} (hl : 3 ≤ left) (hr : 3 ≤ right) {first second : ℚ[X]}
    (leftEq : f left = f 2 * first) (rightEq : f right = f 3 * second) : ¬ Associated first second := by
  intro same
  obtain ⟨oneLeft, twoLeft⟩ := quotient_values (by omega) (by decide) leftEq
  obtain ⟨oneRight, twoRight⟩ := quotient_values (by omega) (by decide) rightEq
  rw [associated_normalized oneLeft oneRight same] at twoLeft
  norm_num at twoLeft twoRight
  have rational : 9 * (1 + (2 : ℚ)^left) = 5 * (1 + (2 : ℚ)^right) := by linarith
  have integral : 9 * (1 + (2 : ℕ)^left) = 5 * (1 + (2 : ℕ)^right) := by exact_mod_cast rational
  rw [show left = 3 + (left - 3) by omega, show right = 3 + (right - 3) by omega, pow_add, pow_add] at integral
  omega

theorem form_1 : f 1 = (C (1 / 2 : ℚ) * (X + X ^ 2)) := by
  apply by_difference (by decide)
  · norm_num
  · intro point; simp <;> ring

theorem form_2 : f 2 = (C (1 / 6 : ℚ) * (X + 3 * X ^ 2 + 2 * X ^ 3)) := by
  apply by_difference (by decide)
  · norm_num
  · intro point; simp <;> ring

theorem form_3 : f 3 = (C (1 / 4 : ℚ) * (X ^ 2 + 2 * X ^ 3 + X ^ 4)) := by
  apply by_difference (by decide)
  · norm_num
  · intro point; simp <;> ring

theorem form_4 : f 4 = (C (1 / 30 : ℚ) * (-X + 10 * X ^ 3 + 15 * X ^ 4 + 6 * X ^ 5)) := by
  apply by_difference (by decide)
  · norm_num
  · intro point; simp <;> ring

theorem form_5 : f 5 = (C (1 / 12 : ℚ) * (-X ^ 2 + 5 * X ^ 4 + 6 * X ^ 5 + 2 * X ^ 6)) := by
  apply by_difference (by decide)
  · norm_num
  · intro point; simp <;> ring

theorem form_6 : f 6 = (C (1 / 42 : ℚ) * (X - 7 * X ^ 3 + 21 * X ^ 5 + 21 * X ^ 6 + 6 * X ^ 7)) := by
  apply by_difference (by decide)
  · norm_num
  · intro point; simp <;> ring

theorem form_7 : f 7 = (C (1 / 24 : ℚ) * (2 * X ^ 2 - 7 * X ^ 4 + 14 * X ^ 6 + 12 * X ^ 7 + 3 * X ^ 8)) := by
  apply by_difference (by decide)
  · norm_num
  · intro point; simp <;> ring

theorem form_8 : f 8 = (C (1 / 90 : ℚ) * (-3 * X + 20 * X ^ 3 - 42 * X ^ 5 + 60 * X ^ 7 + 45 * X ^ 8 + 10 * X ^ 9)) := by
  apply by_difference (by decide)
  · norm_num
  · intro point; simp <;> ring

theorem form_9 : f 9 = (C (1 / 20 : ℚ) * (-3 * X ^ 2 + 10 * X ^ 4 - 14 * X ^ 6 + 15 * X ^ 8 + 10 * X ^ 9 + 2 * X ^ 10)) := by
  apply by_difference (by decide)
  · norm_num
  · intro point; simp <;> ring

theorem form_10 : f 10 = (C (1 / 66 : ℚ) * (5 * X - 33 * X ^ 3 + 66 * X ^ 5 - 66 * X ^ 7 + 55 * X ^ 9 + 33 * X ^ 10 + 6 * X ^ 11)) := by
  apply by_difference (by decide)
  · norm_num
  · intro point; simp <;> ring

private theorem checked_gcd {left right common : ℚ[X]} (lf rf first second : ℚ[X])
    (hl : left = common * lf) (hr : right = common * rf) (bez : first * lf + second * rf = 1) :
    Associated (gcd left right) common := by
  apply associated_of_dvd_dvd
  · have combo : first * left + second * right = common := by rw [hl, hr]; linear_combination common * bez
    rw [← combo]; exact dvd_add ((gcd_dvd_left left right).mul_left first) ((gcd_dvd_right left right).mul_left second)
  · exact dvd_gcd ⟨lf, hl⟩ ⟨rf, hr⟩

theorem exceptional_gcd : Associated (gcd (f 9) (f 10)) (f 1 * (X ^ 2 + X - 1)) := by
  apply checked_gcd (C (1 / 10 : ℚ) * (3 * X - 4 * X ^ 3 + 3 * X ^ 4 + 6 * X ^ 5 + 2 * X ^ 6)) (C (1 / 33 : ℚ) * (-5 + 23 * X ^ 2 - 5 * X ^ 3 - 20 * X ^ 4 + 13 * X ^ 5 + 21 * X ^ 6 + 6 * X ^ 7)) (C (1 / 713 : ℚ) * (-3460 + 13306 * X + 5486 * X ^ 2 - 10216 * X ^ 3 + 8452 * X ^ 4 + 16272 * X ^ 5 + 5424 * X ^ 6)) (C (1 / 3565 : ℚ) * (-23529 - 34254 * X + 23496 * X ^ 2 - 34056 * X ^ 3 - 74580 * X ^ 4 - 29832 * X ^ 5))
  · apply Polynomial.funext; intro point; simp [form_1, form_9] <;> ring
  · apply Polynomial.funext; intro point; simp [form_1, form_10] <;> ring
  · apply Polynomial.funext; intro point; simp <;> ring

set_option maxHeartbeats 3600000 in
theorem window_ordered (left right : ℕ) (lo : 2 ≤ left) (order : left ≤ right) (upper : right ≤ 10)
    (diagonal : left ≠ right ∨ left ≤ 3) (exclude : ¬ (left = 9 ∧ right = 10)) :
    Associated (gcd (f left) (f right)) (if Odd left ∧ Odd right then f 3 else if Even left ∧ Even right then f 2 else f 1) := by
  have pair_2_2 : Associated (gcd (f 2) (f 2)) (f 2) := by
    apply checked_gcd (1) (1) 0 (1)
    · apply Polynomial.funext; intro point; simp [form_2] <;> ring
    · apply Polynomial.funext; intro point; simp [form_2] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_2_3 : Associated (gcd (f 2) (f 3)) (f 1) := by
    apply checked_gcd (C (1 / 3 : ℚ) * (1 + 2 * X)) (C (1 / 2 : ℚ) * (X + X ^ 2)) (3 + 6 * X) (-8)
    · apply Polynomial.funext; intro point; simp [form_1, form_2] <;> ring
    · apply Polynomial.funext; intro point; simp [form_1, form_3] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_2_4 : Associated (gcd (f 2) (f 4)) (f 2) := by
    apply checked_gcd (1) (C (1 / 5 : ℚ) * (-1 + 3 * X + 3 * X ^ 2)) (1) 0
    · apply Polynomial.funext; intro point; simp [form_2] <;> ring
    · apply Polynomial.funext; intro point; simp [form_2, form_4] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_2_5 : Associated (gcd (f 2) (f 5)) (f 1) := by
    apply checked_gcd (C (1 / 3 : ℚ) * (1 + 2 * X)) (C (1 / 6 : ℚ) * (-X + X ^ 2 + 4 * X ^ 3 + 2 * X ^ 4)) (3 + 2 * X - 12 * X ^ 2 - 8 * X ^ 3) (16)
    · apply Polynomial.funext; intro point; simp [form_1, form_2] <;> ring
    · apply Polynomial.funext; intro point; simp [form_1, form_5] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_2_6 : Associated (gcd (f 2) (f 6)) (f 2) := by
    apply checked_gcd (1) (C (1 / 7 : ℚ) * (1 - 3 * X + 6 * X ^ 3 + 3 * X ^ 4)) (1) 0
    · apply Polynomial.funext; intro point; simp [form_2] <;> ring
    · apply Polynomial.funext; intro point; simp [form_2, form_6] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_2_7 : Associated (gcd (f 2) (f 7)) (f 1) := by
    apply checked_gcd (C (1 / 3 : ℚ) * (1 + 2 * X)) (C (1 / 12 : ℚ) * (2 * X - 2 * X ^ 2 - 5 * X ^ 3 + 5 * X ^ 4 + 9 * X ^ 5 + 3 * X ^ 6)) (C (1 / 17 : ℚ) * (51 + 26 * X - 180 * X ^ 2 + 40 * X ^ 3 + 240 * X ^ 4 + 96 * X ^ 5)) (C (1 / 17 : ℚ) * (-256))
    · apply Polynomial.funext; intro point; simp [form_1, form_2] <;> ring
    · apply Polynomial.funext; intro point; simp [form_1, form_7] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_2_8 : Associated (gcd (f 2) (f 8)) (f 2) := by
    apply checked_gcd (1) (C (1 / 15 : ℚ) * (-3 + 9 * X - X ^ 2 - 15 * X ^ 3 + 5 * X ^ 4 + 15 * X ^ 5 + 5 * X ^ 6)) (1) 0
    · apply Polynomial.funext; intro point; simp [form_2] <;> ring
    · apply Polynomial.funext; intro point; simp [form_2, form_8] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_2_9 : Associated (gcd (f 2) (f 9)) (f 1) := by
    apply checked_gcd (C (1 / 3 : ℚ) * (1 + 2 * X)) (C (1 / 10 : ℚ) * (-3 * X + 3 * X ^ 2 + 7 * X ^ 3 - 7 * X ^ 4 - 7 * X ^ 5 + 7 * X ^ 6 + 8 * X ^ 7 + 2 * X ^ 8)) (C (1 / 155 : ℚ) * (465 + 222 * X - 1596 * X ^ 2 + 504 * X ^ 3 + 1680 * X ^ 4 - 672 * X ^ 5 - 1344 * X ^ 6 - 384 * X ^ 7)) (C (1 / 31 : ℚ) * (256))
    · apply Polynomial.funext; intro point; simp [form_1, form_2] <;> ring
    · apply Polynomial.funext; intro point; simp [form_1, form_9] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_2_10 : Associated (gcd (f 2) (f 10)) (f 2) := by
    apply checked_gcd (1) (C (1 / 11 : ℚ) * (5 - 15 * X + 2 * X ^ 2 + 24 * X ^ 3 - 10 * X ^ 4 - 18 * X ^ 5 + 8 * X ^ 6 + 12 * X ^ 7 + 3 * X ^ 8)) (1) 0
    · apply Polynomial.funext; intro point; simp [form_2] <;> ring
    · apply Polynomial.funext; intro point; simp [form_2, form_10] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_3_3 : Associated (gcd (f 3) (f 3)) (f 3) := by
    apply checked_gcd (1) (1) 0 (1)
    · apply Polynomial.funext; intro point; simp [form_3] <;> ring
    · apply Polynomial.funext; intro point; simp [form_3] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_3_4 : Associated (gcd (f 3) (f 4)) (f 1) := by
    apply checked_gcd (C (1 / 2 : ℚ) * (X + X ^ 2)) (C (1 / 15 : ℚ) * (-1 + X + 9 * X ^ 2 + 6 * X ^ 3)) (-2 + 24 * X + 24 * X ^ 2) (-15 - 30 * X)
    · apply Polynomial.funext; intro point; simp [form_1, form_3] <;> ring
    · apply Polynomial.funext; intro point; simp [form_1, form_4] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_3_5 : Associated (gcd (f 3) (f 5)) (f 3) := by
    apply checked_gcd (1) (C (1 / 3 : ℚ) * (-1 + 2 * X + 2 * X ^ 2)) (1) 0
    · apply Polynomial.funext; intro point; simp [form_3] <;> ring
    · apply Polynomial.funext; intro point; simp [form_3, form_5] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_3_6 : Associated (gcd (f 3) (f 6)) (f 1) := by
    apply checked_gcd (C (1 / 2 : ℚ) * (X + X ^ 2)) (C (1 / 21 : ℚ) * (1 - X - 6 * X ^ 2 + 6 * X ^ 3 + 15 * X ^ 4 + 6 * X ^ 5)) (-2 + 18 * X - 6 * X ^ 2 - 48 * X ^ 3 - 24 * X ^ 4) (21 + 42 * X)
    · apply Polynomial.funext; intro point; simp [form_1, form_3] <;> ring
    · apply Polynomial.funext; intro point; simp [form_1, form_6] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_3_7 : Associated (gcd (f 3) (f 7)) (f 3) := by
    apply checked_gcd (1) (C (1 / 6 : ℚ) * (2 - 4 * X - X ^ 2 + 6 * X ^ 3 + 3 * X ^ 4)) (1) 0
    · apply Polynomial.funext; intro point; simp [form_3] <;> ring
    · apply Polynomial.funext; intro point; simp [form_3, form_7] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_3_8 : Associated (gcd (f 3) (f 8)) (f 1) := by
    apply checked_gcd (C (1 / 2 : ℚ) * (X + X ^ 2)) (C (1 / 45 : ℚ) * (-3 + 3 * X + 17 * X ^ 2 - 17 * X ^ 3 - 25 * X ^ 4 + 25 * X ^ 5 + 35 * X ^ 6 + 10 * X ^ 7)) (C (1 / 3 : ℚ) * (-6 + 52 * X - 18 * X ^ 2 - 100 * X ^ 3 + 50 * X ^ 4 + 120 * X ^ 5 + 40 * X ^ 6)) (-15 - 30 * X)
    · apply Polynomial.funext; intro point; simp [form_1, form_3] <;> ring
    · apply Polynomial.funext; intro point; simp [form_1, form_8] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_3_9 : Associated (gcd (f 3) (f 9)) (f 3) := by
    apply checked_gcd (1) (C (1 / 5 : ℚ) * (-3 + 6 * X + X ^ 2 - 8 * X ^ 3 + X ^ 4 + 6 * X ^ 5 + 2 * X ^ 6)) (1) 0
    · apply Polynomial.funext; intro point; simp [form_3] <;> ring
    · apply Polynomial.funext; intro point; simp [form_3, form_9] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_3_10 : Associated (gcd (f 3) (f 10)) (f 1) := by
    apply checked_gcd (C (1 / 2 : ℚ) * (X + X ^ 2)) (C (1 / 33 : ℚ) * (5 - 5 * X - 28 * X ^ 2 + 28 * X ^ 3 + 38 * X ^ 4 - 38 * X ^ 5 - 28 * X ^ 6 + 28 * X ^ 7 + 27 * X ^ 8 + 6 * X ^ 9)) (C (1 / 5 : ℚ) * (-10 + 86 * X - 30 * X ^ 2 - 158 * X ^ 3 + 82 * X ^ 4 + 126 * X ^ 5 - 70 * X ^ 6 - 96 * X ^ 7 - 24 * X ^ 8)) (C (1 / 5 : ℚ) * (33 + 66 * X))
    · apply Polynomial.funext; intro point; simp [form_1, form_3] <;> ring
    · apply Polynomial.funext; intro point; simp [form_1, form_10] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_4_5 : Associated (gcd (f 4) (f 5)) (f 1) := by
    apply checked_gcd (C (1 / 15 : ℚ) * (-1 + X + 9 * X ^ 2 + 6 * X ^ 3)) (C (1 / 6 : ℚ) * (-X + X ^ 2 + 4 * X ^ 3 + 2 * X ^ 4)) (-15 + 20 * X + 150 * X ^ 2 + 100 * X ^ 3) (-14 - 120 * X - 120 * X ^ 2)
    · apply Polynomial.funext; intro point; simp [form_1, form_4] <;> ring
    · apply Polynomial.funext; intro point; simp [form_1, form_5] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_4_6 : Associated (gcd (f 4) (f 6)) (f 2) := by
    apply checked_gcd (C (1 / 5 : ℚ) * (-1 + 3 * X + 3 * X ^ 2)) (C (1 / 7 : ℚ) * (1 - 3 * X + 6 * X ^ 3 + 3 * X ^ 4)) (10 - 15 * X - 15 * X ^ 2) (21)
    · apply Polynomial.funext; intro point; simp [form_2, form_4] <;> ring
    · apply Polynomial.funext; intro point; simp [form_2, form_6] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_4_7 : Associated (gcd (f 4) (f 7)) (f 1) := by
    apply checked_gcd (C (1 / 15 : ℚ) * (-1 + X + 9 * X ^ 2 + 6 * X ^ 3)) (C (1 / 12 : ℚ) * (2 * X - 2 * X ^ 2 - 5 * X ^ 3 + 5 * X ^ 4 + 9 * X ^ 5 + 3 * X ^ 6)) (C (1 / 17 : ℚ) * (-255 + 35 * X + 1170 * X ^ 2 - 770 * X ^ 3 - 2325 * X ^ 4 - 930 * X ^ 5)) (C (1 / 17 : ℚ) * (116 + 1488 * X + 1488 * X ^ 2))
    · apply Polynomial.funext; intro point; simp [form_1, form_4] <;> ring
    · apply Polynomial.funext; intro point; simp [form_1, form_7] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_4_8 : Associated (gcd (f 4) (f 8)) (f 2) := by
    apply checked_gcd (C (1 / 5 : ℚ) * (-1 + 3 * X + 3 * X ^ 2)) (C (1 / 15 : ℚ) * (-3 + 9 * X - X ^ 2 - 15 * X ^ 3 + 5 * X ^ 4 + 15 * X ^ 5 + 5 * X ^ 6)) (C (1 / 5 : ℚ) * (56 - 75 * X - 30 * X ^ 2 + 90 * X ^ 3 + 45 * X ^ 4)) (C (1 / 5 : ℚ) * (-81))
    · apply Polynomial.funext; intro point; simp [form_2, form_4] <;> ring
    · apply Polynomial.funext; intro point; simp [form_2, form_8] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_4_9 : Associated (gcd (f 4) (f 9)) (f 1) := by
    apply checked_gcd (C (1 / 15 : ℚ) * (-1 + X + 9 * X ^ 2 + 6 * X ^ 3)) (C (1 / 10 : ℚ) * (-3 * X + 3 * X ^ 2 + 7 * X ^ 3 - 7 * X ^ 4 - 7 * X ^ 5 + 7 * X ^ 6 + 8 * X ^ 7 + 2 * X ^ 8)) (C (1 / 248 : ℚ) * (-3720 + 699 * X + 17340 * X ^ 2 - 9000 * X ^ 3 - 20235 * X ^ 4 + 13116 * X ^ 5 + 21210 * X ^ 6 + 6060 * X ^ 7)) (C (1 / 124 : ℚ) * (-491 - 6060 * X - 6060 * X ^ 2))
    · apply Polynomial.funext; intro point; simp [form_1, form_4] <;> ring
    · apply Polynomial.funext; intro point; simp [form_1, form_9] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_4_10 : Associated (gcd (f 4) (f 10)) (f 2) := by
    apply checked_gcd (C (1 / 5 : ℚ) * (-1 + 3 * X + 3 * X ^ 2)) (C (1 / 11 : ℚ) * (5 - 15 * X + 2 * X ^ 2 + 24 * X ^ 3 - 10 * X ^ 4 - 18 * X ^ 5 + 8 * X ^ 6 + 12 * X ^ 7 + 3 * X ^ 8)) (C (1 / 14 : ℚ) * (155 - 210 * X - 75 * X ^ 2 + 225 * X ^ 3 - 135 * X ^ 5 - 45 * X ^ 6)) (C (1 / 14 : ℚ) * (99))
    · apply Polynomial.funext; intro point; simp [form_2, form_4] <;> ring
    · apply Polynomial.funext; intro point; simp [form_2, form_10] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_5_6 : Associated (gcd (f 5) (f 6)) (f 1) := by
    apply checked_gcd (C (1 / 6 : ℚ) * (-X + X ^ 2 + 4 * X ^ 3 + 2 * X ^ 4)) (C (1 / 21 : ℚ) * (1 - X - 6 * X ^ 2 + 6 * X ^ 3 + 15 * X ^ 4 + 6 * X ^ 5)) (10 - 30 * X - 54 * X ^ 2 - 48 * X ^ 3 - 24 * X ^ 4) (21 + 56 * X + 42 * X ^ 2 + 28 * X ^ 3)
    · apply Polynomial.funext; intro point; simp [form_1, form_5] <;> ring
    · apply Polynomial.funext; intro point; simp [form_1, form_6] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_5_7 : Associated (gcd (f 5) (f 7)) (f 3) := by
    apply checked_gcd (C (1 / 3 : ℚ) * (-1 + 2 * X + 2 * X ^ 2)) (C (1 / 6 : ℚ) * (2 - 4 * X - X ^ 2 + 6 * X ^ 3 + 3 * X ^ 4)) (5 - 6 * X - 6 * X ^ 2) (8)
    · apply Polynomial.funext; intro point; simp [form_3, form_5] <;> ring
    · apply Polynomial.funext; intro point; simp [form_3, form_7] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_5_8 : Associated (gcd (f 5) (f 8)) (f 1) := by
    apply checked_gcd (C (1 / 6 : ℚ) * (-X + X ^ 2 + 4 * X ^ 3 + 2 * X ^ 4)) (C (1 / 45 : ℚ) * (-3 + 3 * X + 17 * X ^ 2 - 17 * X ^ 3 - 25 * X ^ 4 + 25 * X ^ 5 + 35 * X ^ 6 + 10 * X ^ 7)) (C (1 / 3 : ℚ) * (78 + 60 * X - 130 * X ^ 2 - 180 * X ^ 3 + 410 * X ^ 4 + 600 * X ^ 5 + 200 * X ^ 6)) (-15 - 80 * X - 150 * X ^ 2 - 100 * X ^ 3)
    · apply Polynomial.funext; intro point; simp [form_1, form_5] <;> ring
    · apply Polynomial.funext; intro point; simp [form_1, form_8] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_5_9 : Associated (gcd (f 5) (f 9)) (f 3) := by
    apply checked_gcd (C (1 / 3 : ℚ) * (-1 + 2 * X + 2 * X ^ 2)) (C (1 / 5 : ℚ) * (-3 + 6 * X + X ^ 2 - 8 * X ^ 3 + X ^ 4 + 6 * X ^ 5 + 2 * X ^ 6)) (6 - 6 * X - 3 * X ^ 2 + 6 * X ^ 3 + 3 * X ^ 4) (-5)
    · apply Polynomial.funext; intro point; simp [form_3, form_5] <;> ring
    · apply Polynomial.funext; intro point; simp [form_3, form_9] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_5_10 : Associated (gcd (f 5) (f 10)) (f 1) := by
    apply checked_gcd (C (1 / 6 : ℚ) * (-X + X ^ 2 + 4 * X ^ 3 + 2 * X ^ 4)) (C (1 / 33 : ℚ) * (5 - 5 * X - 28 * X ^ 2 + 28 * X ^ 3 + 38 * X ^ 4 - 38 * X ^ 5 - 28 * X ^ 6 + 28 * X ^ 7 + 27 * X ^ 8 + 6 * X ^ 9)) (C (1 / 55 : ℚ) * (1270 + 642 * X - 2330 * X ^ 2 - 3426 * X ^ 3 + 3454 * X ^ 4 + 3042 * X ^ 5 - 4250 * X ^ 6 - 4512 * X ^ 7 - 1128 * X ^ 8)) (C (1 / 5 : ℚ) * (33 + 160 * X + 282 * X ^ 2 + 188 * X ^ 3))
    · apply Polynomial.funext; intro point; simp [form_1, form_5] <;> ring
    · apply Polynomial.funext; intro point; simp [form_1, form_10] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_6_7 : Associated (gcd (f 6) (f 7)) (f 1) := by
    apply checked_gcd (C (1 / 21 : ℚ) * (1 - X - 6 * X ^ 2 + 6 * X ^ 3 + 15 * X ^ 4 + 6 * X ^ 5)) (C (1 / 12 : ℚ) * (2 * X - 2 * X ^ 2 - 5 * X ^ 3 + 5 * X ^ 4 + 9 * X ^ 5 + 3 * X ^ 6)) (C (1 / 17 : ℚ) * (357 - 217 * X - 2205 * X ^ 2 + 490 * X ^ 3 + 2940 * X ^ 4 + 1176 * X ^ 5)) (C (1 / 17 : ℚ) * (164 + 1344 * X - 2688 * X ^ 3 - 1344 * X ^ 4))
    · apply Polynomial.funext; intro point; simp [form_1, form_6] <;> ring
    · apply Polynomial.funext; intro point; simp [form_1, form_7] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_6_8 : Associated (gcd (f 6) (f 8)) (f 2) := by
    apply checked_gcd (C (1 / 7 : ℚ) * (1 - 3 * X + 6 * X ^ 3 + 3 * X ^ 4)) (C (1 / 15 : ℚ) * (-3 + 9 * X - X ^ 2 - 15 * X ^ 3 + 5 * X ^ 4 + 15 * X ^ 5 + 5 * X ^ 6)) (C (1 / 13 : ℚ) * (658 - 1050 * X - 315 * X ^ 2 + 1470 * X ^ 3 + 735 * X ^ 4)) (C (1 / 13 : ℚ) * (405 - 945 * X - 945 * X ^ 2))
    · apply Polynomial.funext; intro point; simp [form_2, form_6] <;> ring
    · apply Polynomial.funext; intro point; simp [form_2, form_8] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_6_9 : Associated (gcd (f 6) (f 9)) (f 1) := by
    apply checked_gcd (C (1 / 21 : ℚ) * (1 - X - 6 * X ^ 2 + 6 * X ^ 3 + 15 * X ^ 4 + 6 * X ^ 5)) (C (1 / 10 : ℚ) * (-3 * X + 3 * X ^ 2 + 7 * X ^ 3 - 7 * X ^ 4 - 7 * X ^ 5 + 7 * X ^ 6 + 8 * X ^ 7 + 2 * X ^ 8)) (C (1 / 4805 : ℚ) * (100905 + 25809 * X - 386652 * X ^ 2 + 167328 * X ^ 3 + 476385 * X ^ 4 - 131964 * X ^ 5 - 322518 * X ^ 6 - 92148 * X ^ 7)) (C (1 / 961 : ℚ) * (-2384 - 34698 * X - 8370 * X ^ 2 + 52656 * X ^ 3 + 26328 * X ^ 4))
    · apply Polynomial.funext; intro point; simp [form_1, form_6] <;> ring
    · apply Polynomial.funext; intro point; simp [form_1, form_9] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_6_10 : Associated (gcd (f 6) (f 10)) (f 2) := by
    apply checked_gcd (C (1 / 7 : ℚ) * (1 - 3 * X + 6 * X ^ 3 + 3 * X ^ 4)) (C (1 / 11 : ℚ) * (5 - 15 * X + 2 * X ^ 2 + 24 * X ^ 3 - 10 * X ^ 4 - 18 * X ^ 5 + 8 * X ^ 6 + 12 * X ^ 7 + 3 * X ^ 8)) (C (1 / 31 : ℚ) * (1792 - 2814 * X - 882 * X ^ 2 + 3171 * X ^ 3 - 147 * X ^ 4 - 2079 * X ^ 5 - 693 * X ^ 6)) (C (1 / 31 : ℚ) * (-495 + 1089 * X + 1089 * X ^ 2))
    · apply Polynomial.funext; intro point; simp [form_2, form_6] <;> ring
    · apply Polynomial.funext; intro point; simp [form_2, form_10] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_7_8 : Associated (gcd (f 7) (f 8)) (f 1) := by
    apply checked_gcd (C (1 / 12 : ℚ) * (2 * X - 2 * X ^ 2 - 5 * X ^ 3 + 5 * X ^ 4 + 9 * X ^ 5 + 3 * X ^ 6)) (C (1 / 45 : ℚ) * (-3 + 3 * X + 17 * X ^ 2 - 17 * X ^ 3 - 25 * X ^ 4 + 25 * X ^ 5 + 35 * X ^ 6 + 10 * X ^ 7)) (C (1 / 153 : ℚ) * (744 + 8172 * X - 4648 * X ^ 2 - 12600 * X ^ 3 + 26300 * X ^ 4 + 39120 * X ^ 5 + 13040 * X ^ 6)) (C (1 / 51 : ℚ) * (-765 - 145 * X + 1710 * X ^ 2 - 7010 * X ^ 3 - 12225 * X ^ 4 - 4890 * X ^ 5))
    · apply Polynomial.funext; intro point; simp [form_1, form_7] <;> ring
    · apply Polynomial.funext; intro point; simp [form_1, form_8] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_7_9 : Associated (gcd (f 7) (f 9)) (f 3) := by
    apply checked_gcd (C (1 / 6 : ℚ) * (2 - 4 * X - X ^ 2 + 6 * X ^ 3 + 3 * X ^ 4)) (C (1 / 5 : ℚ) * (-3 + 6 * X + X ^ 2 - 8 * X ^ 3 + X ^ 4 + 6 * X ^ 5 + 2 * X ^ 6)) (C (1 / 19 : ℚ) * (210 - 264 * X - 96 * X ^ 2 + 336 * X ^ 3 + 168 * X ^ 4)) (C (1 / 19 : ℚ) * (85 - 210 * X - 210 * X ^ 2))
    · apply Polynomial.funext; intro point; simp [form_3, form_7] <;> ring
    · apply Polynomial.funext; intro point; simp [form_3, form_9] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_7_10 : Associated (gcd (f 7) (f 10)) (f 1) := by
    apply checked_gcd (C (1 / 12 : ℚ) * (2 * X - 2 * X ^ 2 - 5 * X ^ 3 + 5 * X ^ 4 + 9 * X ^ 5 + 3 * X ^ 6)) (C (1 / 33 : ℚ) * (5 - 5 * X - 28 * X ^ 2 + 28 * X ^ 3 + 38 * X ^ 4 - 38 * X ^ 5 - 28 * X ^ 6 + 28 * X ^ 7 + 27 * X ^ 8 + 6 * X ^ 9)) (C (1 / 935 : ℚ) * (13460 + 70596 * X - 61120 * X ^ 2 - 166728 * X ^ 3 + 120572 * X ^ 4 + 138816 * X ^ 5 - 130240 * X ^ 6 - 151296 * X ^ 7 - 37824 * X ^ 8)) (C (1 / 85 : ℚ) * (561 - 785 * X - 3357 * X ^ 2 + 5642 * X ^ 3 + 11820 * X ^ 4 + 4728 * X ^ 5))
    · apply Polynomial.funext; intro point; simp [form_1, form_7] <;> ring
    · apply Polynomial.funext; intro point; simp [form_1, form_10] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_8_9 : Associated (gcd (f 8) (f 9)) (f 1) := by
    apply checked_gcd (C (1 / 45 : ℚ) * (-3 + 3 * X + 17 * X ^ 2 - 17 * X ^ 3 - 25 * X ^ 4 + 25 * X ^ 5 + 35 * X ^ 6 + 10 * X ^ 7)) (C (1 / 10 : ℚ) * (-3 * X + 3 * X ^ 2 + 7 * X ^ 3 - 7 * X ^ 4 - 7 * X ^ 5 + 7 * X ^ 6 + 8 * X ^ 7 + 2 * X ^ 8)) (C (1 / 31 : ℚ) * (-465 + 348 * X + 2800 * X ^ 2 - 1080 * X ^ 3 - 2670 * X ^ 4 + 2432 * X ^ 5 + 3500 * X ^ 6 + 1000 * X ^ 7)) (C (1 / 279 : ℚ) * (-1626 - 11800 * X + 1380 * X ^ 2 + 16360 * X ^ 3 - 16820 * X ^ 4 - 30000 * X ^ 5 - 10000 * X ^ 6))
    · apply Polynomial.funext; intro point; simp [form_1, form_8] <;> ring
    · apply Polynomial.funext; intro point; simp [form_1, form_9] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have pair_8_10 : Associated (gcd (f 8) (f 10)) (f 2) := by
    apply checked_gcd (C (1 / 15 : ℚ) * (-3 + 9 * X - X ^ 2 - 15 * X ^ 3 + 5 * X ^ 4 + 15 * X ^ 5 + 5 * X ^ 6)) (C (1 / 11 : ℚ) * (5 - 15 * X + 2 * X ^ 2 + 24 * X ^ 3 - 10 * X ^ 4 - 18 * X ^ 5 + 8 * X ^ 6 + 12 * X ^ 7 + 3 * X ^ 8)) (C (1 / 389 : ℚ) * (87780 - 144585 * X - 43875 * X ^ 2 + 163350 * X ^ 3 - 13500 * X ^ 4 - 114210 * X ^ 5 - 38070 * X ^ 6)) (C (1 / 389 : ℚ) * (39479 - 61050 * X - 14520 * X ^ 2 + 93060 * X ^ 3 + 46530 * X ^ 4))
    · apply Polynomial.funext; intro point; simp [form_2, form_8] <;> ring
    · apply Polynomial.funext; intro point; simp [form_2, form_10] <;> ring
    · apply Polynomial.funext; intro point; simp <;> ring
  have rows : left = 2 ∨ left = 3 ∨ left = 4 ∨ left = 5 ∨ left = 6 ∨ left = 7 ∨ left = 8 := by omega
  rcases rows with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have columns : right = 2 ∨ right = 3 ∨ right = 4 ∨ right = 5 ∨ right = 6 ∨ right = 7 ∨ right = 8 ∨ right = 9 ∨ right = 10 := by omega
    rcases columns with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [if_neg (by decide : ¬ (Odd 2 ∧ Odd 2)), if_pos (by decide : Even 2 ∧ Even 2)]; exact pair_2_2
    · rw [if_neg (by decide : ¬ (Odd 2 ∧ Odd 3)), if_neg (by decide : ¬ (Even 2 ∧ Even 3))]; exact pair_2_3
    · rw [if_neg (by decide : ¬ (Odd 2 ∧ Odd 4)), if_pos (by decide : Even 2 ∧ Even 4)]; exact pair_2_4
    · rw [if_neg (by decide : ¬ (Odd 2 ∧ Odd 5)), if_neg (by decide : ¬ (Even 2 ∧ Even 5))]; exact pair_2_5
    · rw [if_neg (by decide : ¬ (Odd 2 ∧ Odd 6)), if_pos (by decide : Even 2 ∧ Even 6)]; exact pair_2_6
    · rw [if_neg (by decide : ¬ (Odd 2 ∧ Odd 7)), if_neg (by decide : ¬ (Even 2 ∧ Even 7))]; exact pair_2_7
    · rw [if_neg (by decide : ¬ (Odd 2 ∧ Odd 8)), if_pos (by decide : Even 2 ∧ Even 8)]; exact pair_2_8
    · rw [if_neg (by decide : ¬ (Odd 2 ∧ Odd 9)), if_neg (by decide : ¬ (Even 2 ∧ Even 9))]; exact pair_2_9
    · rw [if_neg (by decide : ¬ (Odd 2 ∧ Odd 10)), if_pos (by decide : Even 2 ∧ Even 10)]; exact pair_2_10
  · have columns : right = 3 ∨ right = 4 ∨ right = 5 ∨ right = 6 ∨ right = 7 ∨ right = 8 ∨ right = 9 ∨ right = 10 := by omega
    rcases columns with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [if_pos (by decide : Odd 3 ∧ Odd 3)]; exact pair_3_3
    · rw [if_neg (by decide : ¬ (Odd 3 ∧ Odd 4)), if_neg (by decide : ¬ (Even 3 ∧ Even 4))]; exact pair_3_4
    · rw [if_pos (by decide : Odd 3 ∧ Odd 5)]; exact pair_3_5
    · rw [if_neg (by decide : ¬ (Odd 3 ∧ Odd 6)), if_neg (by decide : ¬ (Even 3 ∧ Even 6))]; exact pair_3_6
    · rw [if_pos (by decide : Odd 3 ∧ Odd 7)]; exact pair_3_7
    · rw [if_neg (by decide : ¬ (Odd 3 ∧ Odd 8)), if_neg (by decide : ¬ (Even 3 ∧ Even 8))]; exact pair_3_8
    · rw [if_pos (by decide : Odd 3 ∧ Odd 9)]; exact pair_3_9
    · rw [if_neg (by decide : ¬ (Odd 3 ∧ Odd 10)), if_neg (by decide : ¬ (Even 3 ∧ Even 10))]; exact pair_3_10
  · have columns : right = 5 ∨ right = 6 ∨ right = 7 ∨ right = 8 ∨ right = 9 ∨ right = 10 := by omega
    rcases columns with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [if_neg (by decide : ¬ (Odd 4 ∧ Odd 5)), if_neg (by decide : ¬ (Even 4 ∧ Even 5))]; exact pair_4_5
    · rw [if_neg (by decide : ¬ (Odd 4 ∧ Odd 6)), if_pos (by decide : Even 4 ∧ Even 6)]; exact pair_4_6
    · rw [if_neg (by decide : ¬ (Odd 4 ∧ Odd 7)), if_neg (by decide : ¬ (Even 4 ∧ Even 7))]; exact pair_4_7
    · rw [if_neg (by decide : ¬ (Odd 4 ∧ Odd 8)), if_pos (by decide : Even 4 ∧ Even 8)]; exact pair_4_8
    · rw [if_neg (by decide : ¬ (Odd 4 ∧ Odd 9)), if_neg (by decide : ¬ (Even 4 ∧ Even 9))]; exact pair_4_9
    · rw [if_neg (by decide : ¬ (Odd 4 ∧ Odd 10)), if_pos (by decide : Even 4 ∧ Even 10)]; exact pair_4_10
  · have columns : right = 6 ∨ right = 7 ∨ right = 8 ∨ right = 9 ∨ right = 10 := by omega
    rcases columns with rfl | rfl | rfl | rfl | rfl
    · rw [if_neg (by decide : ¬ (Odd 5 ∧ Odd 6)), if_neg (by decide : ¬ (Even 5 ∧ Even 6))]; exact pair_5_6
    · rw [if_pos (by decide : Odd 5 ∧ Odd 7)]; exact pair_5_7
    · rw [if_neg (by decide : ¬ (Odd 5 ∧ Odd 8)), if_neg (by decide : ¬ (Even 5 ∧ Even 8))]; exact pair_5_8
    · rw [if_pos (by decide : Odd 5 ∧ Odd 9)]; exact pair_5_9
    · rw [if_neg (by decide : ¬ (Odd 5 ∧ Odd 10)), if_neg (by decide : ¬ (Even 5 ∧ Even 10))]; exact pair_5_10
  · have columns : right = 7 ∨ right = 8 ∨ right = 9 ∨ right = 10 := by omega
    rcases columns with rfl | rfl | rfl | rfl
    · rw [if_neg (by decide : ¬ (Odd 6 ∧ Odd 7)), if_neg (by decide : ¬ (Even 6 ∧ Even 7))]; exact pair_6_7
    · rw [if_neg (by decide : ¬ (Odd 6 ∧ Odd 8)), if_pos (by decide : Even 6 ∧ Even 8)]; exact pair_6_8
    · rw [if_neg (by decide : ¬ (Odd 6 ∧ Odd 9)), if_neg (by decide : ¬ (Even 6 ∧ Even 9))]; exact pair_6_9
    · rw [if_neg (by decide : ¬ (Odd 6 ∧ Odd 10)), if_pos (by decide : Even 6 ∧ Even 10)]; exact pair_6_10
  · have columns : right = 8 ∨ right = 9 ∨ right = 10 := by omega
    rcases columns with rfl | rfl | rfl
    · rw [if_neg (by decide : ¬ (Odd 7 ∧ Odd 8)), if_neg (by decide : ¬ (Even 7 ∧ Even 8))]; exact pair_7_8
    · rw [if_pos (by decide : Odd 7 ∧ Odd 9)]; exact pair_7_9
    · rw [if_neg (by decide : ¬ (Odd 7 ∧ Odd 10)), if_neg (by decide : ¬ (Even 7 ∧ Even 10))]; exact pair_7_10
  · have columns : right = 9 ∨ right = 10 := by omega
    rcases columns with rfl | rfl
    · rw [if_neg (by decide : ¬ (Odd 8 ∧ Odd 9)), if_neg (by decide : ¬ (Even 8 ∧ Even 9))]; exact pair_8_9
    · rw [if_neg (by decide : ¬ (Odd 8 ∧ Odd 10)), if_pos (by decide : Even 8 ∧ Even 10)]; exact pair_8_10

theorem coprime_low {term : ℚ[X]} (irr : Irreducible term) (large : 6 < term.natDegree)
    (index : ℕ) (lo : 2 ≤ index) (hi : index ≤ 10) : IsCoprime term (f index) := by
  have safe (part : ℚ[X]) (nonzero : part ≠ 0) (small : part.natDegree ≤ 6) : IsCoprime term part :=
    (irr.isCoprime_or_dvd part).resolve_right (fun divides => large.not_ge ((Polynomial.natDegree_le_of_dvd divides nonzero).trans small))
  have easy (number : ℕ) (upper : number ≤ 5) : IsCoprime term (f number) := by
    apply safe
    · intro zero; have deg := degree_formula number; rw [zero, natDegree_zero] at deg; omega
    · rw [degree_formula]; omega
  interval_cases index
  · exact easy _ (by decide)
  · exact easy _ (by decide)
  · exact easy _ (by decide)
  · exact easy _ (by decide)
  · have shape : f 6 = f 2 * ((C (1 / 7 : ℚ) * (1 - 3 * X + 6 * X ^ 3 + 3 * X ^ 4))) := by apply Polynomial.funext; intro point; simp [form_6, form_2] <;> ring
    rw [shape]; apply IsCoprime.mul_right (easy _ (by decide))
    apply safe
    · intro zero; have atOne := congrArg (Polynomial.eval 1) zero; norm_num at atOne
    · compute_degree <;> norm_num
  · have shape : f 7 = f 3 * ((C (1 / 6 : ℚ) * (2 - 4 * X - X ^ 2 + 6 * X ^ 3 + 3 * X ^ 4))) := by apply Polynomial.funext; intro point; simp [form_7, form_3] <;> ring
    rw [shape]; apply IsCoprime.mul_right (easy _ (by decide))
    apply safe
    · intro zero; have atOne := congrArg (Polynomial.eval 1) zero; norm_num at atOne
    · compute_degree <;> norm_num
  · have shape : f 8 = f 2 * ((C (1 / 15 : ℚ) * (-3 + 9 * X - X ^ 2 - 15 * X ^ 3 + 5 * X ^ 4 + 15 * X ^ 5 + 5 * X ^ 6))) := by apply Polynomial.funext; intro point; simp [form_8, form_2] <;> ring
    rw [shape]; apply IsCoprime.mul_right (easy _ (by decide))
    apply safe
    · intro zero; have atOne := congrArg (Polynomial.eval 1) zero; norm_num at atOne
    · compute_degree <;> norm_num
  · have shape : f 9 = f 3 * ((C (1 / 5 : ℚ) * (-3 + 6 * X + X ^ 2 - 8 * X ^ 3 + X ^ 4 + 6 * X ^ 5 + 2 * X ^ 6))) := by apply Polynomial.funext; intro point; simp [form_9, form_3] <;> ring
    rw [shape]; apply IsCoprime.mul_right (easy _ (by decide))
    apply safe
    · intro zero; have atOne := congrArg (Polynomial.eval 1) zero; norm_num at atOne
    · compute_degree <;> norm_num
  · have shape : f 10 = f 2 * ((-1 + X + X ^ 2) * (C (1 / 11 : ℚ) * (-5 + 10 * X + 3 * X ^ 2 - 11 * X ^ 3 + 2 * X ^ 4 + 9 * X ^ 5 + 3 * X ^ 6))) := by apply Polynomial.funext; intro point; simp [form_10, form_2] <;> ring
    rw [shape]; apply IsCoprime.mul_right (easy _ (by decide))
    apply IsCoprime.mul_right
    · apply safe
      · intro zero; have atOne := congrArg (Polynomial.eval 1) zero; norm_num at atOne
      · compute_degree <;> norm_num
    · apply safe
      · intro zero; have atOne := congrArg (Polynomial.eval 1) zero; norm_num at atOne
      · compute_degree <;> norm_num

private theorem drop_factor (core extra fixed : ℚ[X]) (disjoint : IsCoprime extra fixed) :
    Associated (gcd (core * extra) fixed) (gcd core fixed) := by
  apply associated_of_dvd_dvd
  · apply dvd_gcd _ (gcd_dvd_right _ _)
    have relative := disjoint.symm.of_isCoprime_of_dvd_left (gcd_dvd_right (core * extra) fixed)
    exact relative.dvd_of_dvd_mul_right (gcd_dvd_left _ _)
  · exact dvd_gcd ((gcd_dvd_left core fixed).trans (dvd_mul_right _ _)) (gcd_dvd_right _ _)

private theorem small_window (left right : ℕ) (ll : 2 ≤ left) (lu : left ≤ 10) (rl : 2 ≤ right) (ru : right ≤ 10)
    (diagonal : left ≠ right ∨ left ≤ 3) (exclude : ¬ (left = 9 ∧ right = 10)) (other : ¬ (left = 10 ∧ right = 9)) :
    Associated (gcd (f left) (f right)) (if Odd left ∧ Odd right then f 3 else if Even left ∧ Even right then f 2 else f 1) := by
  by_cases order : left ≤ right
  · exact window_ordered left right ll order ru diagonal exclude
  · apply (gcd_comm' _ _).trans
    have reverse := window_ordered right left rl (by omega) lu (Or.inl (by omega)) (by tauto)
    simpa only [and_comm] using reverse

def H1 : Prop := ∀ number : ℕ, 10 < number → Even number →
  ∃ factor : ℚ[X], Irreducible factor ∧ f number = f 2 * factor

def H2 : Prop := ∀ number : ℕ, 10 < number → Odd number →
  ∃ factor : ℚ[X], Irreducible factor ∧ f number = f 3 * factor

theorem main : H1 → H2 → type_of% @OMA.S_mse_5049175.main := by
  intro evenCase oddCase left right hl hr different exclude other
  let base := fun number : ℕ => if Even number then 2 else 3
  let short := fun number : ℕ => if 10 < number then base number else number
  have bounds (number : ℕ) : 2 ≤ base number ∧ base number ≤ 3 := by dsimp only [base]; split <;> decide
  have shortened (number : ℕ) (lo : 2 ≤ number) : 2 ≤ short number ∧ short number ≤ 10 := by
    have limits := bounds number
    dsimp only [short]; split <;> omega
  have parity (number : ℕ) : (Even (short number) ↔ Even number) ∧ (Odd (short number) ↔ Odd number) := by
    by_cases big : 10 < number
    · by_cases even : Even number
      · have odd := Nat.not_odd_iff_even.mpr even
        norm_num [short, base, big, even, odd]
      · have odd := Nat.not_even_iff_odd.mp even
        norm_num [short, base, big, even, odd]
    · simp [short, big]
  have data (number : ℕ) (large : 10 < number) : ∃ factor : ℚ[X], Irreducible factor ∧
      f number = f (base number) * factor ∧ 6 < factor.natDegree := by
    have existence : ∃ factor : ℚ[X], Irreducible factor ∧ f number = f (base number) * factor := by
      by_cases even : Even number
      · simpa only [base, if_pos even] using evenCase number large even
      · simpa only [base, if_neg even] using oddCase number large (Nat.not_even_iff_odd.mp even)
    obtain ⟨factor, irr, eqn⟩ := existence
    refine ⟨factor, irr, eqn, ?_⟩
    have nonzero : f (base number) ≠ 0 := by
      intro zero; have deg := degree_formula (base number); rw [zero, natDegree_zero] at deg; omega
    have degree := degree_formula number
    rw [eqn, natDegree_mul nonzero irr.ne_zero, degree_formula] at degree
    have limits := bounds number
    omega
  have discard (source fixed : ℕ) (sourceLo : 2 ≤ source) (fixedLo : 2 ≤ fixed) (distinct : source ≠ fixed) :
      Associated (gcd (f source) (f fixed)) (gcd (f (short source)) (f fixed)) := by
    by_cases high : 10 < source
    · obtain ⟨first, irFirst, eqFirst, degFirst⟩ := data source high
      simp only [short, if_pos high, eqFirst]
      apply drop_factor
      by_cases low : fixed ≤ 10
      · exact coprime_low irFirst degFirst fixed fixedLo low
      · obtain ⟨second, irSecond, eqSecond, _⟩ := data fixed (by omega)
        rw [eqSecond]
        apply IsCoprime.mul_right
        · have ob := bounds fixed
          exact coprime_low irFirst degFirst (base fixed) ob.1 (by omega)
        · apply (irFirst.isCoprime_or_dvd second).resolve_right
          intro divides
          have same := irFirst.associated_of_dvd irSecond divides
          by_cases evSource : Even source <;> by_cases evFixed : Even fixed <;>
            simp only [base, evSource, evFixed, if_true, if_false] at eqFirst eqSecond
          · exact distinct (same_base_separates (by omega) (by omega) (by decide) eqFirst eqSecond same)
          · exact mixed_separates (by omega) (by omega) eqFirst eqSecond same
          · exact mixed_separates (by omega) (by omega) eqSecond eqFirst same.symm
          · exact distinct (same_base_separates (by omega) (by omega) (by decide) eqFirst eqSecond same)
    · simp only [short, if_neg high]; exact Associated.refl _
  have sLeft := shortened left (by omega)
  have sRight := shortened right (by omega)
  have one := discard left right (by omega) (by omega) different
  have two : Associated (gcd (f (short left)) (f right)) (gcd (f (short left)) (f (short right))) := by
    by_cases big : 10 < right
    · have opposite := discard right (short left) (by omega) sLeft.1 (by omega)
      exact (gcd_comm' _ _).trans (opposite.trans (gcd_comm' _ _))
    · simp only [short, if_neg big]; exact Associated.refl _
  have sameSmall (number value : ℕ) (larger : 3 < value) (equal : short number = value) : number = value := by
    have limits := bounds number
    dsimp only [short] at equal; split at equal <;> omega
  have diagonal : short left ≠ short right ∨ short left ≤ 3 := by
    by_contra! equal
    apply different
    exact (sameSmall left (short left) equal.2 rfl).trans (sameSmall right (short left) equal.2 equal.1.symm).symm
  have badFirst : ¬ (short left = 9 ∧ short right = 10) := fun bad => exclude ⟨sameSmall _ _ (by decide) bad.1, sameSmall _ _ (by decide) bad.2⟩
  have badSecond : ¬ (short left = 10 ∧ short right = 9) := fun bad => other ⟨sameSmall _ _ (by decide) bad.1, sameSmall _ _ (by decide) bad.2⟩
  have final := small_window (short left) (short right) sLeft.1 sLeft.2 sRight.1 sRight.2 diagonal badFirst badSecond
  simp only [(parity left).1, (parity left).2, (parity right).1, (parity right).2] at final
  exact one.trans (two.trans final)

end OMA.R_mse_5049175_R2
