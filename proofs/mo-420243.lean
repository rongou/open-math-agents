import OMAStatements.S_mo_420243
open OMA.S_mo_420243

-- Unfold all definitions, split the six claims, clear denominators with field_simp
-- (it finds z ≠ a, x ≠ 0 in context) and let grind finish; the derivatives go by simp.
theorem OMA.solution : type_of% @OMA.S_mo_420243.main := by
  unfold cubic quartic X Y Z W H
  and_intros <;> intros <;> (try field_simp) <;> (try simp [deriv_fun_sub, differentiableAt_pow]) <;> grind
