import OMAStatements.S_mo_467537

open OMA.S_mo_467537 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_467537.main) := by
  intro h
  have p13 : Nat.Prime 13 := by decide
  have p3 : Nat.Prime 3 := by decide
  have p2 : Nat.Prime 2 := by decide
  have pf13 : (13 : ℕ).primeFactors = {13} := p13.primeFactors
  have pf243 : (243 : ℕ).primeFactors = {3} := by
    change (3 ^ 5 : ℕ).primeFactors = {3}
    exact Nat.primeFactors_prime_pow (by decide) p3
  have fac13 : (13 : ℕ).factorization 13 = 1 := by
    rw [p13.factorization]
    simp
  have fac243 : (243 : ℕ).factorization 3 = 5 := by
    change (3 ^ 5 : ℕ).factorization 3 = 5
    rw [p3.factorization_pow]
    simp
  have w : W 13 243 = -5022 := by
    unfold W arithDeriv
    rw [pf13, pf243]
    simp only [Finset.sum_singleton, fac13, fac243]
    norm_num
  have rsum : natRad (13 + 243) = 2 := by
    unfold natRad
    change ∏ p ∈ (2 ^ 8 : ℕ).primeFactors, p = 2
    rw [Nat.primeFactors_prime_pow (by decide) p2, Finset.prod_singleton]
  have rprod : natRad (13 * 243) = 39 := by
    unfold natRad
    rw [Nat.primeFactors_mul (by decide) (by decide), pf13, pf243]
    simp
  classical
  let g : ℂ[X] := (X + C 13) + (X + C 3)^5
  have hg : fPoly 13 + fPoly 243 = g := by
    unfold fPoly
    rw [pf13, pf243]
    simp [fac13, fac243, g, C_ofNat]
  have hm : g.Monic := by
    dsimp [g]
    apply Monic.add_of_right ((monic_X_add_C (3 : ℂ)).pow 5)
    rw [degree_X_add_C, degree_pow, degree_X_add_C]
    norm_num
  have hs : g.Separable := by
    rw [separable_def, isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ g g.derivative]
    intro a
    simp only [coe_aeval_eq_eval]
    by_cases ha : g.eval a = 0
    · right
      intro hb
      have e1 : a + 13 + (a + 3)^5 = 0 := by
        simpa [g] using ha
      have e2 : 1 + 5 * (a + 3)^4 = 0 := by
        simpa [g, derivative_pow] using hb
      have e3 : 4 * a + 62 = 0 := by
        linear_combination 5 * e1 - (a + 3) * e2
      have ea : a = -31 / 2 := by
        linear_combination (1 / 4 : ℂ) * e3
      rw [ea] at e2
      norm_num at e2
    · exact Or.inl ha
  have hr : polyRad g = g := by
    conv_rhs => rw [(IsAlgClosed.splits g).eq_prod_roots_of_monic hm]
    unfold polyRad
    change (g.roots.toFinset.val.map (fun a => X - C a)).prod =
      (g.roots.map (fun a => X - C a)).prod
    rw [Multiset.toFinset_val, (nodup_roots hs).dedup]
  have ev : g.eval 0 = 256 := by norm_num [g]
  specialize h 13 243 (by decide) (by decide) (by decide) (by rw [w]; decide)
  rw [hg, hr, ev, w, rsum, rprod, Complex.norm_ofNat] at h
  norm_num at h
