import OMAStatements.S_mo_172232
import Mathlib
open OMA.S_mo_172232

theorem OMA.solution : type_of% @OMA.S_mo_172232.main := by
  refine ⟨fun t _ => -2 / t, fun t _ => t^3, fun _ _ => 0, ?_, ?_, 1, by norm_num, 0, by norm_num⟩
  · refine ⟨by fun_prop, ?_, ?_⟩
    · intro t x
      simp [deriv_pow]
      norm_num
      by_cases ht : t = 0
      · simp [ht]
      · field_simp
        <;> ring
    · intro x
      norm_num [deriv_pow]
  · refine ⟨by fun_prop, ?_, ?_⟩ <;> simp
