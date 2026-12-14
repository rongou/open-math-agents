import OMAStatements.S_mo_158433
import Mathlib

/-!
Disproof of question 1: the phases can make a whole column vanish.

Take `n = 2`, `ω = (1, 2)` and `φ = (-1, -2)`. Then `ω_1 = 1`, `ω_2 = 2`, `ω_1 + ω_2 = 3` and
`ω_1 - ω_2 = -1` all have absolute value strictly between `0` and `π`, so none of them is in `πℤ`.
But the first column is `sin(ω_j · 1 + φ_j) = sin 0 = 0` for both rows, so `det A = 0`.
-/

open OMA.S_mo_158433

namespace OMA.MO158433Disproof

theorem not_mul_pi (x : ℝ) (h0 : x ≠ 0) (h1 : |x| < Real.pi) (q : ℤ) : x ≠ q * Real.pi := by
  intro hx
  rcases eq_or_ne q 0 with rfl | hq
  · rw [Int.cast_zero, zero_mul] at hx
    exact h0 hx
  · have hq1 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
    have h2 : |x| = |(q : ℝ)| * Real.pi := by rw [hx, abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]

theorem small (x : ℝ) (h0 : x ≠ 0) (h1 : |x| ≤ 3) (q : ℤ) : x ≠ q * Real.pi :=
  not_mul_pi x h0 (h1.trans_lt Real.pi_gt_three) q

end OMA.MO158433Disproof

open OMA.MO158433Disproof in
/-- `ω = (1, 2)`, `φ = (-1, -2)`: all the conditions hold but the first column is zero. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158433.main) := by
  intro h
  refine h 2 ![1, 2] ![-1, -2] ?_ ?_ ?_
  · intro j q
    fin_cases j
    · exact small 1 (by norm_num) (by norm_num [abs_of_pos]) q
    · exact small 2 (by norm_num) (by norm_num [abs_of_pos]) q
  · intro j k hjk q
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · refine ⟨?_, ?_⟩
      · convert small 3 (by norm_num) (by norm_num [abs_of_pos]) q using 1
        norm_num
      · convert small (-1) (by norm_num) (by norm_num) q using 1
        norm_num
    · refine ⟨?_, ?_⟩
      · convert small 3 (by norm_num) (by norm_num [abs_of_pos]) q using 1
        norm_num
      · convert small 1 (by norm_num) (by norm_num) q using 1
        norm_num
    · exact absurd rfl hjk
  · rw [Matrix.det_fin_two]
    norm_num [A]
