import OMAStatements.S_mo_421235
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_421235.main := by
  refine ⟨?_, ?_, fun n w => ?_⟩
  · simp [Fin.sum_univ_four, OMA.S_mo_421235.sample]
  · simp [Fin.sum_univ_four, OMA.S_mo_421235.sample]
    norm_num
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    rw [mul_div_cancel_left₀ _ hn]
    fin_cases w <;> simp [OMA.S_mo_421235.sample] <;> norm_num
