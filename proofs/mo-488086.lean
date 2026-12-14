import OMAStatements.S_mo_488086

open OMA.S_mo_488086

theorem OMA.solution : type_of% @OMA.S_mo_488086.main := by
  intro k l r m hk hl hm f g n
  simp only [OMA.S_mo_488086.U, OMA.S_mo_488086.bracket, OMA.S_mo_488086.translate,
    OMA.S_mo_488086.Dpow, map_smul, map_sum, PowerSeries.coeff_mk,
    PowerSeries.coeff_mul, smul_eq_mul]
  conv_rhs => rw [mul_assoc, Finset.sum_mul]
