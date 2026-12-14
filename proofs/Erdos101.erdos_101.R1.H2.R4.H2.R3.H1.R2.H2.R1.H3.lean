import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R3_H1_R2_H2_R1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R3_H1_R2_H2_R1.H3 := by
  intro P hP hPdeg a b c hab hac hbc hc_line ha0 hb0 hc0
  classical
  let v0 : ℝ := b 0 - a 0
  let v1 : ℝ := b 1 - a 1
  let D : ℝ := v0 ^ 2 + v1 ^ 2
  have hD_pos : 0 < D := by
    by_contra hD_nonpos
    have hD0 : D ≤ 0 := not_lt.mp hD_nonpos
    have hv0 : v0 = 0 := by nlinarith [sq_nonneg v0, sq_nonneg v1]
    have hv1 : v1 = 0 := by nlinarith [sq_nonneg v0, sq_nonneg v1]
    apply hab
    exact PiLp.ext fun i => by
      fin_cases i
      · exact (sub_eq_zero.mp hv0).symm
      · exact (sub_eq_zero.mp hv1).symm
  have hD_ne : D ≠ 0 := hD_pos.ne'
  let C : ℝ →+* MvPolynomial (Fin 2) ℝ := MvPolynomial.C
  let X0 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  let g0 : MvPolynomial (Fin 2) ℝ := C (a 0) + C v0 * X0 - C v1 * X1
  let g1 : MvPolynomial (Fin 2) ℝ := C (a 1) + C v1 * X0 + C v0 * X1
  let φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ := MvPolynomial.aeval ![g0, g1]
  let h0 : MvPolynomial (Fin 2) ℝ :=
    C (D⁻¹ * v0) * (X0 - C (a 0)) + C (D⁻¹ * v1) * (X1 - C (a 1))
  let h1 : MvPolynomial (Fin 2) ℝ :=
    C (D⁻¹ * (-v1)) * (X0 - C (a 0)) + C (D⁻¹ * v0) * (X1 - C (a 1))
  let ψ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ := MvPolynomial.aeval ![h0, h1]
  have hCD : C D⁻¹ * (C v0 ^ 2 + C v1 ^ 2) = 1 := by
    rw [← map_pow, ← map_pow, ← map_add, ← map_mul]
    have hinv : D⁻¹ * D = 1 := inv_mul_cancel₀ hD_ne
    simpa [D] using congrArg C hinv
  have h_ψg0 : ψ g0 = X0 := by
    have hstep : ψ g0 = C (a 0) + C v0 * h0 - C v1 * h1 := by
      simp [g0, ψ, C, X0, X1]
    calc
      ψ g0 = C (a 0) + C v0 * h0 - C v1 * h1 := hstep
      _ = X0 + (C D⁻¹ * (C v0 ^ 2 + C v1 ^ 2) - 1) * (X0 - C (a 0)) := by
        simp only [h0, h1, map_mul, map_neg]; ring
      _ = X0 := by rw [hCD]; ring
  have h_ψg1 : ψ g1 = X1 := by
    have hstep : ψ g1 = C (a 1) + C v1 * h0 + C v0 * h1 := by
      simp [g1, ψ, C, X0, X1]
    calc
      ψ g1 = C (a 1) + C v1 * h0 + C v0 * h1 := hstep
      _ = X1 + (C D⁻¹ * (C v0 ^ 2 + C v1 ^ 2) - 1) * (X1 - C (a 1)) := by
        simp only [h0, h1, map_mul, map_neg]; ring
      _ = X1 := by rw [hCD]; ring
  have h_φh0 : φ h0 = X0 := by
    have hstep : φ h0 = C (D⁻¹ * v0) * (g0 - C (a 0)) + C (D⁻¹ * v1) * (g1 - C (a 1)) := by
      simp [h0, φ, C, X0, X1]
    calc
      φ h0 = C (D⁻¹ * v0) * (g0 - C (a 0)) + C (D⁻¹ * v1) * (g1 - C (a 1)) := hstep
      _ = X0 + (C D⁻¹ * (C v0 ^ 2 + C v1 ^ 2) - 1) * X0 := by
        simp only [g0, g1, map_mul]; ring
      _ = X0 := by rw [hCD]; ring
  have h_φh1 : φ h1 = X1 := by
    have hstep : φ h1 = C (D⁻¹ * (-v1)) * (g0 - C (a 0)) + C (D⁻¹ * v0) * (g1 - C (a 1)) := by
      simp [h1, φ, C, X0, X1]
    calc
      φ h1 = C (D⁻¹ * (-v1)) * (g0 - C (a 0)) + C (D⁻¹ * v0) * (g1 - C (a 1)) := hstep
      _ = X1 + (C D⁻¹ * (C v0 ^ 2 + C v1 ^ 2) - 1) * X1 := by
        simp only [g0, g1, map_mul, map_neg]; ring
      _ = X1 := by rw [hCD]; ring
  have hψφ : ψ.comp φ = AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    match i with
    | 0 => simpa [AlgHom.comp_apply, φ] using h_ψg0
    | 1 => simpa [AlgHom.comp_apply, φ] using h_ψg1
  have hφψ : φ.comp ψ = AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    match i with
    | 0 => simpa [AlgHom.comp_apply, ψ] using h_φh0
    | 1 => simpa [AlgHom.comp_apply, ψ] using h_φh1
  let Q : MvPolynomial (Fin 2) ℝ := φ P
  have hPQ : ψ Q = P := by
    have := AlgHom.congr_fun hψφ P
    simpa [Q] using this
  have hQ_irred : Irreducible Q := by
    refine ⟨?_, ?_⟩
    · intro hunit
      apply hP.not_isUnit
      rw [← hPQ]
      exact hunit.map ψ.toRingHom
    · intro A B hQAB
      have hPAB : P = ψ A * ψ B := by
        calc
          P = ψ Q := hPQ.symm
          _ = ψ (A * B) := by rw [hQAB]
          _ = ψ A * ψ B := map_mul ψ A B
      rcases hP.isUnit_or_isUnit hPAB with hA | hB
      · left
        have hA' := hA.map φ.toRingHom
        have hφψA : φ (ψ A) = A := by simpa using AlgHom.congr_fun hφψ A
        rwa [← hφψA]
      · right
        have hB' := hB.map φ.toRingHom
        have hφψB : φ (ψ B) = B := by simpa using AlgHom.congr_fun hφψ B
        rwa [← hφψB]
  have deg_bound : ∀ f : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ,
      (∀ i : Fin 2, (f (MvPolynomial.X i)).totalDegree ≤ 1) →
      ∀ p : MvPolynomial (Fin 2) ℝ, (f p).totalDegree ≤ p.totalDegree := by
    intro f hf p
    conv_lhs => rw [p.as_sum, map_sum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
    rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, f.commutes,
      MvPolynomial.algebraMap_eq]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    have hprod : (f (d.prod fun n e => MvPolynomial.X n ^ e)).totalDegree ≤
        d.sum fun _ e => e := by
      rw [Finsupp.prod, map_prod]
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      calc
        ∑ i ∈ d.support, (f (MvPolynomial.X i ^ d i)).totalDegree
          ≤ ∑ i ∈ d.support, d i := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [map_pow]
          refine (MvPolynomial.totalDegree_pow _ _).trans ?_
          exact (Nat.mul_le_mul_left (d i) (hf i)).trans_eq (mul_one (d i))
        _ = d.sum fun _ e => e := rfl
    exact hprod.trans (MvPolynomial.le_totalDegree hd)
  have hg_deg : ∀ i : Fin 2, (φ (MvPolynomial.X i)).totalDegree ≤ 1 := by
    intro i
    match i with
    | 0 =>
      simp only [φ, MvPolynomial.aeval_X, g0, C]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · simp
        · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [X0])
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [X1])
    | 1 =>
      simp only [φ, MvPolynomial.aeval_X, g1, C]
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · simp
        · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [X0])
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [X1])
  have hh_deg : ∀ i : Fin 2, (ψ (MvPolynomial.X i)).totalDegree ≤ 1 := by
    have deg_lin : ∀ (c r : ℝ) (j : Fin 2),
        (MvPolynomial.C c * (MvPolynomial.X j - MvPolynomial.C r)).totalDegree ≤ 1 := by
      intro c r j
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
    intro i
    match i with
    | 0 =>
      simp only [ψ, MvPolynomial.aeval_X, h0, C, X0, X1]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (deg_lin _ _ _) (deg_lin _ _ _))
    | 1 =>
      simp only [ψ, MvPolynomial.aeval_X, h1, C, X0, X1]
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (deg_lin _ _ _) (deg_lin _ _ _))
  have hQdeg : Q.totalDegree = 2 := by
    have h1 : Q.totalDegree ≤ P.totalDegree := deg_bound φ hg_deg P
    have h2 : P.totalDegree ≤ Q.totalDegree := by
      rw [← hPQ]
      exact deg_bound ψ hh_deg Q
    omega
  let π : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial ℝ := MvPolynomial.aeval ![Polynomial.X, 0]
  let q : Polynomial ℝ := π Q
  have hq_exp : q = ∑ d ∈ Q.support.filter (fun d => d 1 = 0),
      Polynomial.C (Q.coeff d) * Polynomial.X ^ (d 0) := by
    dsimp [q]
    conv_lhs => rw [Q.as_sum, map_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Q.support (fun d => d 1 = 0)]
    have hzero : ∑ d ∈ Q.support.filter (fun d => ¬ d 1 = 0),
        π (MvPolynomial.monomial d (Q.coeff d)) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have hd1 : d 1 ≠ 0 := (Finset.mem_filter.mp hd).2
      rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, π.commutes,
        Finsupp.prod, map_prod]
      have h1mem : (1 : Fin 2) ∈ d.support := Finsupp.mem_support_iff.mpr hd1
      have hterm0 : π (MvPolynomial.X 1 ^ d 1) = 0 := by
        simp [π, zero_pow hd1]
      rw [Finset.prod_eq_zero h1mem hterm0, mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : d 1 = 0 := (Finset.mem_filter.mp hd).2
    rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, π.commutes,
      Polynomial.algebraMap_eq]
    have hprod : π (d.prod fun n e => MvPolynomial.X n ^ e) = Polynomial.X ^ (d 0) := by
      rw [Finsupp.prod_of_support_subset d (Finset.subset_univ d.support) _ (fun _ _ => by simp)]
      rw [Fin.prod_univ_two, map_mul, map_pow, map_pow]
      simp [π, hd1]
    rw [hprod]
  have hq_deg : q.natDegree ≤ 2 := by
    rw [hq_exp]
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun d hd => ?_)
    have hd_sup : d ∈ Q.support := (Finset.mem_filter.mp hd).1
    refine (Polynomial.natDegree_C_mul_X_pow_le (Q.coeff d) (d 0)).trans ?_
    have hd0_le : d 0 ≤ d.sum fun _ e => e := by
      rw [Finsupp.sum_fintype d _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    exact hd0_le.trans ((MvPolynomial.le_totalDegree hd_sup).trans_eq hQdeg)
  have hq_eval : ∀ t : ℝ, q.eval t = MvPolynomial.eval (fun i => a i + t * (b i - a i)) P := by
    intro t
    have h_alg : (Polynomial.aeval t).comp (π.comp φ) =
        MvPolynomial.aeval (fun i => a i + t * (b i - a i)) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      match i with
      | 0 =>
        simp [φ, π, g0, v0, C, X0, X1]
        ring
      | 1 =>
        simp [φ, π, g1, v1, C, X0, X1]
        ring
    have hev := AlgHom.congr_fun h_alg P
    simpa [q, Q, Polynomial.coe_aeval_eq_eval, MvPolynomial.aeval_def] using hev
  obtain ⟨r, hr_line⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hc_line
  have h_eval0 : q.eval 0 = 0 := by
    rw [hq_eval 0]
    simpa using ha0
  have h_eval1 : q.eval 1 = 0 := by
    rw [hq_eval 1]
    have heq : (fun i => a i + 1 * (b i - a i)) = fun i => b i := by ext i; ring
    simpa [heq] using hb0
  have h_evalr : q.eval r = 0 := by
    rw [hq_eval r]
    have heq : (fun i => a i + r * (b i - a i)) = fun i => c i := by
      ext i
      rw [← hr_line, AffineMap.lineMap_apply_module]
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    simpa [heq] using hc0
  have hr0 : r ≠ 0 := by
    intro hr
    apply hac
    rw [← hr_line, hr, AffineMap.lineMap_apply_zero]
  have hr1 : r ≠ 1 := by
    intro hr
    apply hbc
    rw [← hr_line, hr, AffineMap.lineMap_apply_one]
  have hq0 : q = 0 := by
    by_contra hq_ne
    have hr_mem : ({0, 1, r} : Finset ℝ) ⊆ q.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h_eval0
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact h_eval1
        · rw [Finset.mem_singleton.mp hx]
          exact h_evalr
    have hcard3 : ({0, 1, r} : Finset ℝ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hr1.symm]
      · simp [hr0.symm]
    have hle := (Finset.card_le_card hr_mem).trans (Multiset.toFinset_card_le q.roots)
    have hroots_le := Polynomial.card_roots' q
    omega
  have h_div_var : ∀ d ∈ Q.support, 1 ≤ d 1 := by
    intro d hd
    by_contra hd1_lt
    have hd1 : d 1 = 0 := by omega
    have hcoeff0 : q.coeff (d 0) = 0 := by rw [hq0, Polynomial.coeff_zero]
    rw [hq_exp, Polynomial.finsetSum_coeff] at hcoeff0
    have hsum_eq : ∑ e ∈ Q.support.filter (fun e => e 1 = 0),
        (Polynomial.C (Q.coeff e) * Polynomial.X ^ (e 0)).coeff (d 0) = Q.coeff d := by
      rw [Finset.sum_eq_single d]
      · simp
      · intro e he hne
        have he1 : e 1 = 0 := (Finset.mem_filter.mp he).2
        have hne0 : e 0 ≠ d 0 := by
          intro h0
          apply hne
          ext i
          match i with
          | 0 => exact h0
          | 1 => rw [he1, hd1]
        simp [hne0.symm]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨hd, hd1⟩)
    rw [hsum_eq] at hcoeff0
    exact (MvPolynomial.mem_support_iff.mp hd) hcoeff0
  let R : MvPolynomial (Fin 2) ℝ :=
    ∑ d ∈ Q.support, MvPolynomial.monomial (d - Finsupp.single 1 1) (Q.coeff d)
  have hQ_eq : Q = X1 * R := by
    conv_lhs => rw [Q.as_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have h1 : 1 ≤ d 1 := h_div_var d hd
    have hsingle : Finsupp.single (1 : Fin 2) 1 + (d - Finsupp.single (1 : Fin 2) 1) = d := by
      ext i
      fin_cases i
      · simp
      · simp; omega
    dsimp [X1]
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, hsingle]
  have unit_deg0 : ∀ U : MvPolynomial (Fin 2) ℝ, IsUnit U → U.totalDegree = 0 := by
    intro U hU
    obtain ⟨V, hUV⟩ := hU.exists_right_inv
    have hU0 : U ≠ 0 := hU.ne_zero
    have hV0 : V ≠ 0 := by
      intro hV
      rw [hV, mul_zero] at hUV
      exact one_ne_zero hUV.symm
    have hdeg := MvPolynomial.totalDegree_mul_of_isDomain hU0 hV0
    rw [hUV, MvPolynomial.totalDegree_one] at hdeg
    omega
  have hX1_deg : X1.totalDegree = 1 := by simp [X1]
  have hX1_ne : X1 ≠ 0 := MvPolynomial.X_ne_zero 1
  have hQ0 : Q ≠ 0 := hQ_irred.ne_zero
  have hR0 : R ≠ 0 := by
    intro hR
    apply hQ0
    rw [hQ_eq, hR, mul_zero]
  have hR_deg : R.totalDegree = 1 := by
    have hmul := MvPolynomial.totalDegree_mul_of_isDomain hX1_ne hR0
    rw [← hQ_eq, hQdeg, hX1_deg] at hmul
    omega
  rcases hQ_irred.isUnit_or_isUnit hQ_eq with hX1 | hR
  · have := unit_deg0 X1 hX1
    omega
  · have := unit_deg0 R hR
    omega
