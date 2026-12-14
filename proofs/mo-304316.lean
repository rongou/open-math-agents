import OMAStatements.S_mo_304316
open OMA.S_mo_304316 Finset
-- One simp call: sum_powerset_neg_one_pow_card collapses the signed sums and det_fin_three expands the determinant.
theorem OMA.solution : type_of% @OMA.S_mo_304316.main := by
  simp [← sum_mul, sum_powerset_neg_one_pow_card, bad, filter_eq_empty_iff, ite_mul, Matrix.det_fin_three]; intros; ring
