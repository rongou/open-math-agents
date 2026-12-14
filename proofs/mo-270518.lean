import OMAStatements.S_mo_270518
import Mathlib
open Matrix
open OMA.S_mo_270518
theorem OMA.solution : type_of% @OMA.S_mo_270518.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [metric, basis, K, trace_fin_two, mul_apply, Fin.sum_univ_two, diagonal_apply, transpose_apply]
  · intro A B C
    simp [metric, connection, bracket, trace_fin_two, mul_apply, Fin.sum_univ_two, transpose_apply]
    ring
  · intro w hw
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [path, one_apply]
    · simp [path, Real.exp_neg, Real.exp_log hw]
    · intro t
      rw [K, ← diagonal_smul, exp_diagonal, Pi.exp_def]
      unfold path
      congr 1
      funext i
      fin_cases i <;> simp [← Real.exp_eq_exp_ℝ]
    · refine ⟨?_, (fun _ => Real.log w • K), ?_, ?_, ?_⟩
      · intro t
        simp [path, Real.exp_neg, Real.exp_ne_zero]
      · intro t
        simp [K]
      · intro t i j
        have h := (hasDerivAt_id t).mul_const (Real.log w)
        fin_cases i <;> fin_cases j <;> simp [path, K, mul_apply, diagonal_apply] <;> first | simpa [mul_comm] using h.exp | simpa [mul_comm] using h.neg.exp | exact hasDerivAt_const _ _
      · intro t i j
        have hc : connection (Real.log w • K) (Real.log w • K) = 0 := by
          ext a b
          fin_cases a <;> fin_cases b <;> simp [connection, bracket, K]
        rw [hc]
        simpa using hasDerivAt_const t ((Real.log w • K) i j)
  · intro g h V W hg hh
    have hi : h * h⁻¹ = 1 := mul_nonsing_inv h (hh ▸ isUnit_one)
    simp only [rightMetric, Matrix.mul_inv_rev]
    simp only [← mul_assoc, mul_assoc V h h⁻¹, mul_assoc W h h⁻¹, hi, mul_one]

