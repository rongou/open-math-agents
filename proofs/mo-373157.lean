import OMAStatements.S_mo_373157

open OMA.S_mo_373157

theorem OMA.solution : type_of% @OMA.S_mo_373157.main := by
  classical
  intro n R C g
  simp only [rowSum, columnSum, signedCount, rowCount, Finset.sum_mul, Finset.mul_sum,
    MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply, one_mul, mul_one]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  have key : ∀ r r' : Equiv.Perm (Fin n), (r * q * r' = g ↔ (r * q)⁻¹ * g = r') := by
    intro r r'
    constructor
    · rintro rfl; group
    · rintro rfl; group
  simp_rw [key, Finset.sum_ite_eq, Finset.card_filter, Finset.sum_filter, Finset.mem_filter,
    Finset.mem_univ, true_and]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp_all
