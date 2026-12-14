import OMAStatements.S_mo_129138

theorem OMA.solution : type_of% @OMA.S_mo_129138.main := by
  constructor
  · intro z hz
    simp only [pow_succ', tsum_mul_left, tsum_geometric_of_norm_lt_one hz, div_eq_mul_inv]
  · intro z w hz hw h
    have hz' : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hz).ne_zero
    have hw' : 1 - w ≠ 0 := (isUnit_one_sub_of_norm_lt_one hw).ne_zero
    have hcross := (div_eq_div_iff hz' hw').mp h
    linear_combination hcross
