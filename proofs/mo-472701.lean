import OMAStatements.S_mo_472701

/-!
Proof of mo-472701. Expanding the product of sums, `coefficient e stubs loops w` is
`∑ g ∈ tables, ∏ v, w v (g v)`; with the weight `1` this is the number of tables, and with
`mark f` the product over vertices regroups (prod_filter, prod_comm, prod_ite_eq) into
`∏ j, multiplicity (g (f j)) (f (j + 1))`.
Credit: @yhay81
-/

open OMA.S_mo_472701

theorem OMA.solution : type_of% @OMA.S_mo_472701.main := by
  intro n d e k _ s l G _
  have h w : coefficient e s l w = ∑ g ∈ G, ∏ v, w v (g v) := by
    simp [coefficient, Finset.prod_univ_sum, ← MvPolynomial.monomial_sum_prod, MvPolynomial.coeff_sum, G, tables, Finset.sum_filter]
  simp [h, mark, Finset.prod_filter, Finset.prod_comm (γ := Fin n), Finset.sum_comm (s := G)]
