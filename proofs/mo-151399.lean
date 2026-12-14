import OMAStatements.S_mo_151399

open OMA.S_mo_151399

theorem OMA.solution : type_of% @OMA.S_mo_151399.main := by
  classical
  intro n r
  rw [Finset.prod_add_one]
  simp_rw [← MvPolynomial.monomial_sum_one]
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  rw [Finset.sum_boole, Nat.cast_id]
  congr 1
  apply Finset.filter_congr
  intro H _
  constructor
  · intro h
    ext v
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, incidence,
      Finsupp.coe_equivFunOnFinite_symm]
    rw [← Finset.card_filter]
    exact h v
  · intro h v
    have := congrArg (fun f => f v) h
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, incidence,
      Finsupp.coe_equivFunOnFinite_symm] at this
    rw [Finset.card_filter]
    exact this
