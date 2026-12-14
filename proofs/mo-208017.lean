import OMAStatements.S_mo_208017

open scoped DirectSum

namespace OMA.S_mo_208017

lemma comp_zero (φ : Fin 2 → Level11Form 2) (P : MvPolynomial (Fin 2) ℂ)
    (hP : P.totalDegree = 2) :
    (MvPolynomial.aeval (fun i => DirectSum.of Level11Form 2 (φ i)) P) 8 = 0 := by
  rw [MvPolynomial.as_sum P, map_sum, DirectSum.sum_apply]
  apply Finset.sum_eq_zero
  intro m hm
  have hd := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two, hP] at hd
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_two, DirectSum.ofPow,
    DirectSum.ofPow, DirectSum.of_mul_of, DirectSum.algebraMap_apply, DirectSum.of_mul_of]
  apply DirectSum.of_eq_of_ne
  simp only [nsmul_eq_mul]
  omega

lemma sq_comp (C : Level11Form 4) (hC : C ≠ 0) :
    ((DirectSum.of Level11Form 4 C) ^ 2) 8 ≠ 0 := by
  rw [pow_two, DirectSum.of_mul_of]
  change (DirectSum.of Level11Form 8 (GradedMonoid.GMul.mul C C)) 8 ≠ 0
  rw [DirectSum.of_eq_same]
  intro h0
  apply hC
  ext z
  have := congrArg (fun f : Level11Form 8 => f z) h0
  change C z * C z = 0 at this
  simpa using this

end OMA.S_mo_208017

theorem OMA.solution : type_of% @OMA.S_mo_208017.main := by
  intro φ C P hC hP h
  exact OMA.S_mo_208017.sq_comp C hC (by rw [h]; exact OMA.S_mo_208017.comp_zero φ P hP)
