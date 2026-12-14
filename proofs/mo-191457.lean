import OMAStatements.S_mo_191457
open Polynomial

open OMA.S_mo_191457

theorem OMA.solution : type_of% @OMA.S_mo_191457.main := by
  refine ⟨by ring, ?_, fun q => by nlinarith [sq_nonneg (q - 1 / 2)]⟩
  rw [coeff_add, coeff_sub, coeff_X_pow, coeff_X,
    coeff_one]
  norm_num
