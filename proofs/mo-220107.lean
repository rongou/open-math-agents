import OMAStatements.S_mo_220107
import Mathlib

-- e = exp (i log 2) is not 1 (its real part cos (log 2) is not 1 since 0 < log 2 < 2 pi).
-- Subtracting the two equations gives (B - D) * (e - 1) = 0, so B = D and then A = C.

theorem OMA.solution : type_of% @OMA.S_mo_220107.main := by
  intro A B C D h1 h2
  have he : Complex.exp ((Real.log 2 : ℂ) * Complex.I) ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
    have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_lt : Real.log 2 < 2 * Real.pi := by
      have h3 := Real.log_two_lt_d9
      have h4 := Real.pi_gt_three
      linarith
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hlog_lt).mp hre
    linarith
  have h3 : (B - D) * (Complex.exp ((Real.log 2 : ℂ) * Complex.I) - 1) = 0 := by
    linear_combination h2 - h1
  have hBD : B = D := by
    rcases mul_eq_zero.mp h3 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd (sub_eq_zero.mp h) he
  refine ⟨?_, hBD⟩
  rw [hBD] at h1
  exact add_right_cancel h1
