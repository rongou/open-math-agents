import OMAStatements.S_mo_206998

open OMA.S_mo_206998

theorem OMA.solution : type_of% @OMA.S_mo_206998.main := by
  intro p n _ a c
  refine Finset.sup_le fun i _ => ?_
  have h : (minimizer p * a i).val = 0 := by
    unfold minimizer
    rw [zero_mul, ZMod.val_zero]
  rw [h]
  exact Nat.zero_le _
