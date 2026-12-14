import OMAStatements.S_arxiv_2309_02511

open OMA.S_arxiv_2309_02511

namespace OMA.P_arxiv_2309_02511

open MvPolynomial

lemma key {k : Type*} [CommRing k] (c : k) (m : ℕ) :
    coeff (xyDegree m) (conic c ^ m) = 1 := by
  have h : conic c = monomial (xyDegree 1) 1 + monomial (Finsupp.single 2 2) (-c) := by
    rw [conic, map_neg, sub_eq_add_neg]
  rw [h, add_pow, coeff_sum, Finset.sum_eq_single m]
  · rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one,
      monomial_pow, coeff_monomial, one_pow, if_pos]
    ext j
    simp [xyDegree]
  · intro i hi hne
    have hi' : i < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
    rw [← C_eq_coe_nat, mul_comm, coeff_C_mul, monomial_pow, monomial_pow, monomial_mul,
      coeff_monomial, if_neg, mul_zero]
    intro heq
    have h2 := congrArg (fun f => f 2) heq
    simp [xyDegree] at h2
    omega
  · intro hm
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm

end OMA.P_arxiv_2309_02511

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_02511.main := by
  intro k _ p e d _ _ ha hd hda sc
  simp only
  have hX : (MvPolynomial.X 2 : MvPolynomial (Fin 3) k) ^ (d - 2) *
      MvPolynomial.X 2 ^ (p ^ e - 1 - (d - 2)) = MvPolynomial.X 2 ^ (p ^ e - 1) := by
    rw [← pow_add, Nat.add_sub_cancel' hda]
  have hC : ∀ q : MvPolynomial (Fin 3) k, q * q ^ (p ^ e - 2) = q ^ (p ^ e - 1) := by
    intro q
    rw [← pow_succ']
    congr 1
    omega
  have hprod : ∀ A B q : MvPolynomial (Fin 3) k, (A * q) * (B * q ^ (p ^ e - 2)) =
      (A * B) * (q * q ^ (p ^ e - 2)) := by
    intro A B q; ring
  rw [hprod, hX, hC, MvPolynomial.X_pow_eq_monomial, add_comm,
    MvPolynomial.coeff_monomial_mul, one_mul]
  exact OMA.P_arxiv_2309_02511.key _ _
