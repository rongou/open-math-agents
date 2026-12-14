import OMAStatements.S_oeis_a177175

open OMA.S_oeis_a177175 PowerSeries Finset

noncomputable def A : ℤ⟦X⟧ := mk a
noncomputable def T : ℤ⟦X⟧ := mk fun n => n+1

lemma hA : A = 1 + C 5*X + X*(A*A) + X^2*T := by
  ext (_|_|n) <;> simp [-eq_intCast, A, a, T, coeff_X_pow_mul', coeff_mul _ (mk a), Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range, sum_add_distrib]
  ring

lemma hT : T - C 2*(X*T) + X^2*T = 1 := by
  ext (_|_|n) <;> simp [-eq_intCast, T, coeff_X_pow_mul', coeff_one]
  ring

noncomputable def B : ℤ⟦X⟧ := (1-X-C 2*X*(1-X)*A)
noncomputable def G : ℤ⟦X⟧ := 1-C 6*X-C 11*X^2+C 32*X^3-C 20*X^4

lemma hB : B*B = G := by
  unfold B G
  linear_combination (norm := simp only [map_ofNat] <;> ring1) -4*X*(1-X)^2*hA - 4*X^3*hT

theorem OMA.solution : type_of% @OMA.S_oeis_a177175.main := by
  rintro (_|_|_|_|_|_|m) h
  any_goals omega
  · decide +kernel
  have := congrArg (coeff (m+6)) (show 2*G*d⁄dX ℤ B = d⁄dX ℤ G*B by rw [←hB]; simp; ring)
  simp [←map_ofNat C,-eq_intCast, add_mul,mul_add,sub_mul,mul_sub,mul_assoc,coeff_C_mul,coeff_succ_X_mul,coeff_X_pow_mul',coeff_derivative,coeff_X,Nat.add_assoc,A,B,G] at this ⊢
  ring_nf at this ⊢
  linarith
