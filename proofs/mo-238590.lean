import OMAStatements.S_mo_238590
import Mathlib
open OMA.S_mo_238590
theorem OMA.solution : type_of% @OMA.S_mo_238590.main := by
  intro C hC
  have kdet : ∀ t : ℝ, Matrix.det (A t - t • 1) = 0 := by
    intro t
    rw [Matrix.det_fin_two]
    simp [A]
    ring
  have kabs : ∀ t : ℝ, ∀ i j, |A t i j - A 0 i j| ≤ t^2/2 := by
    intro t i j
    have := sq_nonneg t
    fin_cases i <;> fin_cases j <;> simp [A] <;> rw [abs_le] <;> constructor <;> linarith
  have hsq : A 0 * A 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A, Matrix.mul_apply, Fin.sum_univ_two]
  have ht : 0 < 1/(2*(C+1)) := by positivity
  refine ⟨1/(2*(C+1)), ht, ?_, ?_, kdet _, hsq, kabs _⟩
  · rw [div_lt_one (by positivity)]
    linarith
  · rw [show C*(1/(2*(C+1)))^2 = (1/(2*(C+1))) * (C/(2*(C+1))) by ring]
    apply mul_lt_of_lt_one_right ht
    rw [div_lt_one (by positivity)]
    linarith
