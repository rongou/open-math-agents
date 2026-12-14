import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H2_R1_H1_R1

private noncomputable def toPP : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial (Polynomial ℝ) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]

private noncomputable def toPP_inv : Polynomial (Polynomial ℝ) →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  { Polynomial.eval₂RingHom (Polynomial.aeval (MvPolynomial.X 0)).toRingHom (MvPolynomial.X 1) with
    commutes' := fun r => by simp [MvPolynomial.algebraMap_eq] }

private lemma toPP_left_inv (p : MvPolynomial (Fin 2) ℝ) : toPP_inv (toPP p) = p := by
  have heq : toPP_inv.comp toPP = AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    match i with
    | 0 => simp [toPP, toPP_inv]
    | 1 => simp [toPP, toPP_inv]
  exact AlgHom.congr_fun heq p

private lemma toPP_algebraMap (r : ℝ) :
    toPP (algebraMap ℝ (MvPolynomial (Fin 2) ℝ) r) = Polynomial.C (Polynomial.C r) := by
  rw [toPP.commutes, IsScalarTower.algebraMap_apply ℝ (Polynomial ℝ) (Polynomial (Polynomial ℝ)),
    Polynomial.algebraMap_eq, Polynomial.algebraMap_eq]

private lemma toPP_right_inv (f : Polynomial (Polynomial ℝ)) : toPP (toPP_inv f) = f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n a =>
    change toPP (Polynomial.eval₂ (Polynomial.aeval (MvPolynomial.X 0)).toRingHom
      (MvPolynomial.X 1) (Polynomial.monomial n a)) = Polynomial.monomial n a
    have hsub : toPP (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) a) =
        Polynomial.C a := by
      induction a using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.C_add]
      | monomial m c =>
        rw [Polynomial.aeval_monomial, map_mul, map_pow, toPP_algebraMap]
        simp only [toPP, MvPolynomial.aeval_X, Matrix.cons_val_zero]
        rw [← Polynomial.C_pow, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial]
    rw [Polynomial.eval₂_monomial, map_mul, map_pow]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hsub]
    simp only [toPP, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero,
      Polynomial.C_mul_X_pow_eq_monomial]

private lemma toPP_coeff_natDegree_le (p : MvPolynomial (Fin 2) ℝ) (k : ℕ) :
    ((toPP p).coeff k).natDegree ≤ p.totalDegree - k := by
  conv_lhs => rw [p.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e he => ?_)
  dsimp only [Function.comp_apply]
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, toPP_algebraMap]
  rw [Finsupp.prod_of_support_subset e (Finset.subset_univ e.support) _ (fun _ _ => by simp)]
  rw [Fin.prod_univ_two, map_mul, map_pow, map_pow]
  simp only [toPP, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hke
  · refine (Polynomial.natDegree_mul_le).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine (Polynomial.natDegree_X_pow_le (e 0)).trans ?_
    have hdeg : e 0 + e 1 ≤ p.totalDegree := by
      have ht := MvPolynomial.le_totalDegree he
      rw [Finsupp.sum_fintype e _ (fun _ => rfl), Fin.sum_univ_two] at ht
      exact ht
    omega
  · simp

private lemma toPP_natDegree_le (p : MvPolynomial (Fin 2) ℝ) :
    (toPP p).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun e he => ?_)
  dsimp only [Function.comp_apply]
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, toPP_algebraMap]
  rw [Finsupp.prod_of_support_subset e (Finset.subset_univ e.support) _ (fun _ _ => by simp)]
  rw [Fin.prod_univ_two, map_mul, map_pow, map_pow]
  simp only [toPP, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have hdeg : e 0 + e 1 ≤ p.totalDegree := by
    have ht := MvPolynomial.le_totalDegree he
    rw [Finsupp.sum_fintype e _ (fun _ => rfl), Fin.sum_univ_two] at ht
    exact ht
  omega

private lemma toPP_eval (p : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    ((toPP p).map (Polynomial.evalRingHom x)).eval y = MvPolynomial.eval ![x, y] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [toPP]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    match i with
    | 0 =>
      rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, MvPolynomial.eval_mul,
        MvPolynomial.eval_X]
      simp [toPP]
    | 1 =>
      rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, MvPolynomial.eval_mul,
        MvPolynomial.eval_X]
      simp [toPP]

private lemma linear_shear_power_coeff (lam : ℝ) (a : ℕ) :
    ((Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C lam) * Polynomial.X) ^ a).natDegree ≤ a ∧
    ((Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C lam) * Polynomial.X) ^ a).coeff a =
      Polynomial.C (lam ^ a) := by
  let L : Polynomial (Polynomial ℝ) :=
    Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C lam) * Polynomial.X
  have hL_deg : L.natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_mul_le).trans (by simp)
  induction a with
  | zero => simp
  | succ a ih =>
    have hdeg_succ : (L ^ (a + 1)).natDegree ≤ a + 1 := by
      rw [pow_succ]
      exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ih.1 hL_deg)
    refine ⟨hdeg_succ, ?_⟩
    rw [pow_succ, mul_add, Polynomial.coeff_add]
    have hlow : (L ^ a * Polynomial.C Polynomial.X).coeff (a + 1) = 0 := by
      refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
      have hdeg_mul : (L ^ a * Polynomial.C Polynomial.X).natDegree ≤ a := by
        calc
          (L ^ a * Polynomial.C Polynomial.X).natDegree
            ≤ (L ^ a).natDegree + (Polynomial.C (Polynomial.X : Polynomial ℝ)).natDegree :=
            Polynomial.natDegree_mul_le
          _ = (L ^ a).natDegree + 0 := by simp
          _ ≤ a := ih.1
      omega
    rw [hlow, zero_add, ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, ih.2,
      ← map_mul, ← pow_succ]

private lemma resultant_natDegree_le_mul {f g : Polynomial (Polynomial ℝ)} {m n : ℕ}
    (hf : ∀ k, (f.coeff k).natDegree ≤ m - k)
    (hg : ∀ k, (g.coeff k).natDegree ≤ n - k) :
    (Polynomial.resultant f g m n).natDegree ≤ m * n := by
  rw [Polynomial.resultant, Matrix.det_apply']
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ => ?_)
  dsimp only [Function.comp_apply]
  have hprod_deg : (∏ i, f.sylvester g m n (σ i) i).natDegree ≤ m * n := by
    by_cases hz : ∃ j : Fin (m + n), f.sylvester g m n (σ j) j = 0
    · obtain ⟨j₀, hj₀⟩ := hz
      rw [Finset.prod_eq_zero (f := fun i => f.sylvester g m n (σ i) i) (Finset.mem_univ j₀) hj₀,
        Polynomial.natDegree_zero]
      exact Nat.zero_le _
    · push Not at hz
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have hterm : ∀ j : Fin (m + n),
          (f.sylvester g m n (σ j) j).natDegree + (σ j).val ≤
            Fin.addCases (fun j₁ : Fin m => n + j₁.val) (fun j₁ : Fin n => m + j₁.val) j := by
        intro j
        refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
        · have hne : f.sylvester g m n (σ (Fin.castAdd n j₁)) (Fin.castAdd n j₁) ≠ 0 := hz _
          have hdef : f.sylvester g m n (σ (Fin.castAdd n j₁)) (Fin.castAdd n j₁) =
              if (σ (Fin.castAdd n j₁)).val ∈ Set.Icc j₁.val (j₁.val + n) then
                g.coeff ((σ (Fin.castAdd n j₁)).val - j₁.val) else 0 := by
            simp [Polynomial.sylvester]
          rw [hdef] at hne
          split_ifs at hne with hmem
          · rw [hdef, if_pos hmem]
            simp only [Fin.addCases_left]
            have h1 : (g.coeff ((σ (Fin.castAdd n j₁)).val - j₁.val)).natDegree ≤
                n - ((σ (Fin.castAdd n j₁)).val - j₁.val) := hg _
            have hlo : j₁.val ≤ (σ (Fin.castAdd n j₁)).val := hmem.1
            have hhi : (σ (Fin.castAdd n j₁)).val ≤ j₁.val + n := hmem.2
            omega
          · exact False.elim (hne rfl)
        · have hne : f.sylvester g m n (σ (Fin.natAdd m j₁)) (Fin.natAdd m j₁) ≠ 0 := hz _
          have hdef : f.sylvester g m n (σ (Fin.natAdd m j₁)) (Fin.natAdd m j₁) =
              if (σ (Fin.natAdd m j₁)).val ∈ Set.Icc j₁.val (j₁.val + m) then
                f.coeff ((σ (Fin.natAdd m j₁)).val - j₁.val) else 0 := by
            simp [Polynomial.sylvester]
          rw [hdef] at hne
          split_ifs at hne with hmem
          · rw [hdef, if_pos hmem]
            simp only [Fin.addCases_right]
            have h1 : (f.coeff ((σ (Fin.natAdd m j₁)).val - j₁.val)).natDegree ≤
                m - ((σ (Fin.natAdd m j₁)).val - j₁.val) := hf _
            have hlo : j₁.val ≤ (σ (Fin.natAdd m j₁)).val := hmem.1
            have hhi : (σ (Fin.natAdd m j₁)).val ≤ j₁.val + m := hmem.2
            omega
          · exact False.elim (hne rfl)
      have hsum_le : ∑ j : Fin (m + n), ((f.sylvester g m n (σ j) j).natDegree + (σ j).val) ≤
          ∑ j : Fin (m + n),
            Fin.addCases (fun j₁ : Fin m => n + j₁.val) (fun j₁ : Fin n => m + j₁.val) j :=
        Finset.sum_le_sum fun j _ => hterm j
      rw [Finset.sum_add_distrib] at hsum_le
      have hσ_sum : ∑ j : Fin (m + n), (σ j).val = ∑ i : Fin (m + n), i.val :=
        Equiv.sum_comp σ (fun i : Fin (m + n) => i.val)
      have h_fin_idx : ∑ i : Fin (m + n), i.val =
          (∑ j₁ : Fin m, j₁.val) + (m * n + ∑ j₁ : Fin n, j₁.val) := by
        rw [Fin.sum_univ_add]
        congr 1
        simp [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      have h_rhs : ∑ j : Fin (m + n),
            Fin.addCases (fun j₁ : Fin m => n + j₁.val) (fun j₁ : Fin n => m + j₁.val) j =
          m * n + ((∑ j₁ : Fin m, j₁.val) + (m * n + ∑ j₁ : Fin n, j₁.val)) := by
        rw [Fin.sum_univ_add]
        simp only [Fin.addCases_left, Fin.addCases_right, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
      rw [hσ_sum, h_fin_idx, h_rhs] at hsum_le
      exact Nat.le_of_add_le_add_right hsum_le
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsig | hsig
  · simpa [hsig] using hprod_deg
  · simpa [hsig] using hprod_deg

private theorem bezout_relPrime :
    ∀ A B : MvPolynomial (Fin 2) ℝ, IsRelPrime A B →
      ∀ U : Finset (EuclideanSpace ℝ (Fin 2)),
        (∀ p ∈ U, MvPolynomial.eval (fun i => p i) A = 0 ∧
          MvPolynomial.eval (fun i => p i) B = 0) →
        U.card ≤ A.totalDegree * B.totalDegree := by
  intro A B hAB U hU
  classical
  have isUnit_eval_ne : ∀ (u : MvPolynomial (Fin 2) ℝ) (p : EuclideanSpace ℝ (Fin 2)),
      IsUnit u → MvPolynomial.eval (fun i => p i) u ≠ 0 := by
    intro u p hu h0
    obtain ⟨v, huv⟩ := hu.exists_right_inv
    have h1 := congrArg (MvPolynomial.eval (fun i => p i)) huv
    rw [map_mul, h0, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have unit_rel_empty : ∀ u : MvPolynomial (Fin 2) ℝ, IsUnit u →
      (∀ p ∈ U, MvPolynomial.eval (fun i => p i) u = 0) → U = ∅ := by
    intro u hu hp
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hpU
    exact isUnit_eval_ne u p hu (hp p hpU)
  by_cases hA0 : A = 0
  · subst hA0
    have hBu : IsUnit B := hAB (dvd_zero B) dvd_rfl
    rw [unit_rel_empty B hBu (fun p hp => (hU p hp).2)]
    simp
  by_cases hB0 : B = 0
  · subst hB0
    have hAu : IsUnit A := hAB dvd_rfl (dvd_zero A)
    rw [unit_rel_empty A hAu (fun p hp => (hU p hp).1)]
    simp
  by_cases hAd0 : A.totalDegree = 0
  · have hAC : A = MvPolynomial.C (A.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hAd0
    have hc0 : A.coeff 0 ≠ 0 := fun h => hA0 (by rw [hAC, h, map_zero])
    have hAu : IsUnit A := by
      have hu := (isUnit_iff_ne_zero.mpr hc0).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)
      rwa [← hAC] at hu
    rw [unit_rel_empty A hAu (fun p hp => (hU p hp).1)]
    simp
  by_cases hBd0 : B.totalDegree = 0
  · have hBC : B = MvPolynomial.C (B.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hBd0
    have hc0 : B.coeff 0 ≠ 0 := fun h => hB0 (by rw [hBC, h, map_zero])
    have hBu : IsUnit B := by
      have hu := (isUnit_iff_ne_zero.mpr hc0).map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)
      rwa [← hBC] at hu
    rw [unit_rel_empty B hBu (fun p hp => (hU p hp).2)]
    simp
  set dA : ℕ := A.totalDegree
  set dB : ℕ := B.totalDegree
  have hdA_pos : 0 < dA := Nat.pos_of_ne_zero hAd0
  let topPoly : MvPolynomial (Fin 2) ℝ → Polynomial ℝ := fun F =>
    ∑ e ∈ F.support.filter (fun e => e 0 + e 1 = F.totalDegree),
      Polynomial.C (F.coeff e) * Polynomial.X ^ (e 0)
  have htop_ne : ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → topPoly F ≠ 0 := by
    intro F hF0
    have hex : ∃ e ∈ F.support, e 0 + e 1 = F.totalDegree := by
      have hne : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hF0
      obtain ⟨e, he, hmax⟩ := Finset.exists_max_image F.support (fun s => s.sum fun _ n => n) hne
      refine ⟨e, he, le_antisymm ?_ ?_⟩
      · have ht := MvPolynomial.le_totalDegree he
        rw [Finsupp.sum_fintype e _ (fun _ => rfl), Fin.sum_univ_two] at ht
        exact ht
      · rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun s hs => ?_
        rw [Finsupp.sum_fintype s _ (fun _ => rfl), Fin.sum_univ_two]
        have hm := hmax s hs
        rw [Finsupp.sum_fintype s _ (fun _ => rfl), Fin.sum_univ_two] at hm
        rw [Finsupp.sum_fintype e _ (fun _ => rfl), Fin.sum_univ_two] at hm
        exact hm
    obtain ⟨e₀, he₀_sup, he₀_deg⟩ := hex
    intro h0
    have hcoeff : (topPoly F).coeff (e₀ 0) = 0 := by rw [h0, Polynomial.coeff_zero]
    dsimp [topPoly] at hcoeff
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single e₀] at hcoeff
    · simp at hcoeff
      exact (MvPolynomial.mem_support_iff.mp he₀_sup) hcoeff
    · intro e he hne
      have he_deg : e 0 + e 1 = F.totalDegree := (Finset.mem_filter.mp he).2
      have hne0 : e 0 ≠ e₀ 0 := by
        intro h0eq
        apply hne
        ext i
        match i with
        | 0 => exact h0eq
        | 1 => omega
      simp [hne0.symm]
    · intro hnot
      exact False.elim (hnot (Finset.mem_filter.mpr ⟨he₀_sup, he₀_deg⟩))
  let W : Polynomial ℝ :=
    topPoly A * topPoly B *
      ∏ pq ∈ U.offDiag, (Polynomial.C (pq.1 0 - pq.2 0) - Polynomial.C (pq.1 1 - pq.2 1) * Polynomial.X)
  have hW_ne : W ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (htop_ne A hA0) (htop_ne B hB0)) ?_
    rw [Finset.prod_ne_zero_iff]
    intro pq hpq
    have hne : pq.1 ≠ pq.2 := (Finset.mem_offDiag.mp hpq).2.2
    intro hlin
    apply hne
    have h0 : pq.1 0 - pq.2 0 = 0 := by
      have := congrArg (fun p : Polynomial ℝ => p.coeff 0) hlin
      simpa using this
    have h1 : -(pq.1 1 - pq.2 1) = 0 := by
      have := congrArg (fun p : Polynomial ℝ => p.coeff 1) hlin
      simpa using this
    apply PiLp.ext
    intro i
    match i with
    | 0 => linarith
    | 1 => linarith
  have hlam : ∃ lam : ℝ, W.eval lam ≠ 0 := by
    by_contra h
    push Not at h
    have hinf : (Set.univ : Set ℝ).Infinite := Set.infinite_univ
    obtain ⟨lam, _, hnot⟩ := hinf.exists_notMem_finset W.roots.toFinset
    apply hnot
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hW_ne]
    exact h lam
  obtain ⟨lam, hlam_W⟩ := hlam
  have htopA_ne : (topPoly A).eval lam ≠ 0 := fun h => hlam_W (by simp [W, h])
  have htopB_ne : (topPoly B).eval lam ≠ 0 := fun h => hlam_W (by simp [W, h])
  have hU_inj : Set.InjOn (fun p : EuclideanSpace ℝ (Fin 2) => p 0 - lam * p 1) U := by
    intro p₁ hp₁ p₂ hp₂ heq
    by_contra hne
    have hmem : (p₁, p₂) ∈ U.offDiag := Finset.mem_offDiag.mpr ⟨hp₁, hp₂, hne⟩
    have hzero : (Polynomial.C (p₁ 0 - p₂ 0) - Polynomial.C (p₁ 1 - p₂ 1) * Polynomial.X).eval lam = 0 := by
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      linarith
    have hprod0 : (∏ pq ∈ U.offDiag,
        (Polynomial.C (pq.1 0 - pq.2 0) - Polynomial.C (pq.1 1 - pq.2 1) * Polynomial.X)).eval lam = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hmem hzero
    apply hlam_W
    dsimp [W]
    rw [Polynomial.eval_mul, Polynomial.eval_mul, hprod0, mul_zero]
  let shear : ℝ → MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ := fun μ =>
    MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C μ * MvPolynomial.X 1, MvPolynomial.X 1]
  have hshear_inv : ∀ μ p, shear (-μ) (shear μ p) = p := by
    intro μ p
    have heq : (shear (-μ)).comp (shear μ) = AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      match i with
      | 0 => simp [shear, map_add, map_mul]
      | 1 => simp [shear]
    exact AlgHom.congr_fun heq p
  have hshear_deg_le : ∀ μ p, (shear μ p).totalDegree ≤ p.totalDegree := by
    intro μ p
    conv_lhs => rw [p.as_sum, map_sum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun e he => ?_)
    rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, (shear μ).commutes,
      MvPolynomial.algebraMap_eq]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, Finsupp.prod, map_prod]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc
      ∑ i ∈ e.support, (shear μ (MvPolynomial.X i ^ e i)).totalDegree
        ≤ ∑ i ∈ e.support, e i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [map_pow]
        refine (MvPolynomial.totalDegree_pow _ _).trans ?_
        have hxi : (shear μ (MvPolynomial.X i)).totalDegree ≤ 1 := by
          match i with
          | 0 =>
            simp only [shear, MvPolynomial.aeval_X, Matrix.cons_val_zero]
            refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
            exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
          | 1 => simp [shear]
        exact (Nat.mul_le_mul_left (e i) hxi).trans_eq (mul_one (e i))
      _ ≤ p.totalDegree := MvPolynomial.le_totalDegree he
  have hshear_deg : ∀ μ p, (shear μ p).totalDegree = p.totalDegree := by
    intro μ p
    refine le_antisymm (hshear_deg_le μ p) ?_
    calc
      p.totalDegree = (shear (-μ) (shear μ p)).totalDegree := by rw [hshear_inv]
      _ ≤ (shear μ p).totalDegree := hshear_deg_le (-μ) (shear μ p)
  have hshear_eval : ∀ μ (p : MvPolynomial (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      MvPolynomial.eval ![v 0 - μ * v 1, v 1] (shear μ p) =
        MvPolynomial.eval (fun i => v i) p := by
    intro μ p v
    have h_alg : (MvPolynomial.aeval ![v 0 - μ * v 1, v 1]).comp (shear μ) =
        MvPolynomial.aeval (fun i => v i) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      match i with
      | 0 => simp [shear]
      | 1 => simp [shear]
    simpa [MvPolynomial.aeval_def] using AlgHom.congr_fun h_alg p
  have htop_coeff : ∀ F : MvPolynomial (Fin 2) ℝ,
      (toPP (shear lam F)).coeff F.totalDegree = Polynomial.C ((topPoly F).eval lam) := by
    intro F
    have hFexp : toPP (shear lam F) =
        ∑ e ∈ F.support, toPP (shear lam (MvPolynomial.monomial e (F.coeff e))) := by
      conv_lhs => rw [F.as_sum, map_sum, map_sum]
    rw [hFexp, Polynomial.finsetSum_coeff]
    have hsplit : ∀ e ∈ F.support,
        (toPP (shear lam (MvPolynomial.monomial e (F.coeff e)))).coeff F.totalDegree =
          if e 0 + e 1 = F.totalDegree then Polynomial.C (F.coeff e * lam ^ e 0) else 0 := by
      intro e he
      rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, (shear lam).commutes,
        map_mul, toPP_algebraMap]
      rw [Finsupp.prod_of_support_subset e (Finset.subset_univ e.support) _ (fun _ _ => by simp)]
      rw [Fin.prod_univ_two, map_mul, map_pow, map_pow, map_mul, map_pow, map_pow]
      have hs0 : toPP (shear lam (MvPolynomial.X 0)) =
          Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C lam) * Polynomial.X := by
        simp [shear, toPP, map_add, map_mul]
      have hs1 : toPP (shear lam (MvPolynomial.X 1)) = Polynomial.X := by
        simp [shear, toPP]
      rw [hs0, hs1]
      have hlp := linear_shear_power_coeff lam (e 0)
      have hdeg_e : e 0 + e 1 ≤ F.totalDegree := by
        have ht := MvPolynomial.le_totalDegree he
        rw [Finsupp.sum_fintype e _ (fun _ => rfl), Fin.sum_univ_two] at ht
        exact ht
      rw [Polynomial.coeff_C_mul]
      split_ifs with hde
      · rw [← hde, Polynomial.coeff_mul_X_pow, hlp.2, ← Polynomial.C_mul]
      · have hlt : (((Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C lam) * Polynomial.X) ^ e 0) *
            Polynomial.X ^ e 1).natDegree < F.totalDegree := by
          refine (Polynomial.natDegree_mul_le).trans_lt ?_
          have hx : (Polynomial.X ^ e 1 : Polynomial (Polynomial ℝ)).natDegree ≤ e 1 :=
            Polynomial.natDegree_X_pow_le (e 1)
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    rw [Finset.sum_congr rfl hsplit, ← Finset.sum_filter]
    dsimp [topPoly]
    rw [Polynomial.eval_finsetSum, map_sum Polynomial.C]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp
  let A' := shear lam A
  let B' := shear lam B
  let f : Polynomial (Polynomial ℝ) := toPP A'
  let g : Polynomial (Polynomial ℝ) := toPP B'
  have hrel_fg : IsRelPrime f g := by
    intro d hdf hdg
    have hdA : toPP_inv d ∣ A' := by
      rcases hdf with ⟨q, hq⟩
      have h1 := congrArg toPP_inv hq
      rw [map_mul, show toPP_inv f = A' from toPP_left_inv A'] at h1
      exact ⟨toPP_inv q, h1⟩
    have hdB : toPP_inv d ∣ B' := by
      rcases hdg with ⟨q, hq⟩
      have h1 := congrArg toPP_inv hq
      rw [map_mul, show toPP_inv g = B' from toPP_left_inv B'] at h1
      exact ⟨toPP_inv q, h1⟩
    have hdA0 : shear (-lam) (toPP_inv d) ∣ A := by
      rcases hdA with ⟨q, hq⟩
      have h1 := congrArg (shear (-lam)) hq
      rw [map_mul, show shear (-lam) A' = A from hshear_inv lam A] at h1
      exact ⟨shear (-lam) q, h1⟩
    have hdB0 : shear (-lam) (toPP_inv d) ∣ B := by
      rcases hdB with ⟨q, hq⟩
      have h1 := congrArg (shear (-lam)) hq
      rw [map_mul, show shear (-lam) B' = B from hshear_inv lam B] at h1
      exact ⟨shear (-lam) q, h1⟩
    have hu : IsUnit (shear (-lam) (toPP_inv d)) := hAB hdA0 hdB0
    have hu' : IsUnit (toPP (shear lam (shear (-lam) (toPP_inv d)))) :=
      hu.map (toPP.comp (shear lam)).toRingHom
    have hback : shear lam (shear (-lam) (toPP_inv d)) = toPP_inv d := by
      have heq : (shear lam).comp (shear (-lam)) = AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ) := by
        refine MvPolynomial.algHom_ext fun i => ?_
        match i with
        | 0 => simp [shear, map_add, map_mul]
        | 1 => simp [shear]
      exact AlgHom.congr_fun heq _
    rwa [hback, toPP_right_inv] at hu'
  have hf_coeff : f.coeff dA = Polynomial.C ((topPoly A).eval lam) := htop_coeff A
  have hg_coeff : g.coeff dB = Polynomial.C ((topPoly B).eval lam) := htop_coeff B
  have hf_deg_eq : f.natDegree = dA := by
    refine le_antisymm ?_ ?_
    · calc
        f.natDegree ≤ A'.totalDegree := toPP_natDegree_le A'
        _ = dA := hshear_deg lam A
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hf_coeff]
      exact Polynomial.C_ne_zero.mpr htopA_ne
  have hg_deg_eq : g.natDegree = dB := by
    refine le_antisymm ?_ ?_
    · calc
        g.natDegree ≤ B'.totalDegree := toPP_natDegree_le B'
        _ = dB := hshear_deg lam B
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hg_coeff]
      exact Polynomial.C_ne_zero.mpr htopB_ne
  have hf_coeff_deg : ∀ k, (f.coeff k).natDegree ≤ dA - k := by
    intro k
    exact (toPP_coeff_natDegree_le A' k).trans (by rw [hshear_deg lam A])
  have hg_coeff_deg : ∀ k, (g.coeff k).natDegree ≤ dB - k := by
    intro k
    exact (toPP_coeff_natDegree_le B' k).trans (by rw [hshear_deg lam B])
  let R : Polynomial ℝ := Polynomial.resultant f g dA dB
  have hR_deg : R.natDegree ≤ dA * dB := resultant_natDegree_le_mul hf_coeff_deg hg_coeff_deg
  have hR_ne : R ≠ 0 := by
    let K := FractionRing (Polynomial ℝ)
    let ι : Polynomial ℝ →+* K := algebraMap (Polynomial ℝ) K
    have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial ℝ) K
    intro hR0
    have hmap0 : Polynomial.resultant (f.map ι) (g.map ι) dA dB = 0 := by
      rw [Polynomial.resultant_map_map, show f.resultant g dA dB = R from rfl, hR0, map_zero]
    have hf_map_deg : (f.map ι).natDegree = dA := by
      refine le_antisymm ((Polynomial.natDegree_map_le).trans hf_deg_eq.le) ?_
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_map, hf_coeff]
      exact fun h => htopA_ne (Polynomial.C_eq_zero.mp (hι_inj (by simpa using h)))
    have hg_map_deg : (g.map ι).natDegree = dB := by
      refine le_antisymm ((Polynomial.natDegree_map_le).trans hg_deg_eq.le) ?_
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_map, hg_coeff]
      exact fun h => htopB_ne (Polynomial.C_eq_zero.mp (hι_inj (by simpa using h)))
    rw [← hf_map_deg, ← hg_map_deg, Polynomial.resultant_eq_zero_iff] at hmap0
    have hncop : ¬ IsCoprime (f.map ι) (g.map ι) := hmap0.2
    let D_K : Polynomial K := EuclideanDomain.gcd (f.map ι) (g.map ι)
    have hDK_f : D_K ∣ f.map ι := EuclideanDomain.gcd_dvd_left _ _
    have hDK_g : D_K ∣ g.map ι := EuclideanDomain.gcd_dvd_right _ _
    have hDK_nu : ¬ IsUnit D_K := by
      intro hunit
      apply hncop
      obtain ⟨u, hu⟩ := hunit
      have hbez : D_K = Polynomial.map ι f * EuclideanDomain.gcdA (Polynomial.map ι f) (Polynomial.map ι g) +
          Polynomial.map ι g * EuclideanDomain.gcdB (Polynomial.map ι f) (Polynomial.map ι g) :=
        EuclideanDomain.gcd_eq_gcd_ab _ _
      refine ⟨EuclideanDomain.gcdA (Polynomial.map ι f) (Polynomial.map ι g) * (↑u⁻¹ : Polynomial K),
        EuclideanDomain.gcdB (Polynomial.map ι f) (Polynomial.map ι g) * (↑u⁻¹ : Polynomial K), ?_⟩
      calc
        EuclideanDomain.gcdA (Polynomial.map ι f) (Polynomial.map ι g) * (↑u⁻¹ : Polynomial K) *
            Polynomial.map ι f +
          EuclideanDomain.gcdB (Polynomial.map ι f) (Polynomial.map ι g) * (↑u⁻¹ : Polynomial K) *
            Polynomial.map ι g
          = D_K * (↑u⁻¹ : Polynomial K) := by rw [hbez]; ring
        _ = (u : Polynomial K) * (↑u⁻¹ : Polynomial K) := by rw [hu]
        _ = 1 := u.mul_inv
    have hf_map_ne : f.map ι ≠ 0 := by
      intro h
      rw [h, Polynomial.natDegree_zero] at hf_map_deg
      exact hdA_pos.ne hf_map_deg
    have hDK_ne : D_K ≠ 0 := fun h => hf_map_ne (zero_dvd_iff.mp (h ▸ hDK_f))
    have hDK_deg : 1 ≤ D_K.natDegree := by
      by_contra hlt
      have h0 : D_K.natDegree = 0 := by omega
      have hDC : D_K = Polynomial.C (D_K.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hc0 : D_K.coeff 0 ≠ 0 := fun h => hDK_ne (by rw [hDC, h, map_zero])
      have hunit : IsUnit D_K := by
        have hu := (isUnit_iff_ne_zero.mpr hc0).map Polynomial.C
        rwa [← hDC] at hu
      exact hDK_nu hunit
    obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finset
      (nonZeroDivisors (Polynomial ℝ)) (D_K.support.image D_K.coeff)
    have hs_mem : ∀ n : ℕ, ∃ a : Polynomial ℝ, ι a = ι (s : Polynomial ℝ) * D_K.coeff n := by
      intro n
      by_cases hn : n ∈ D_K.support
      · obtain ⟨a, ha⟩ := hs (D_K.coeff n) (Finset.mem_image_of_mem _ hn)
        exact ⟨a, by simpa [Algebra.smul_def] using ha⟩
      · exact ⟨0, by simp [Polynomial.notMem_support_iff.mp hn]⟩
    let D : Polynomial (Polynomial ℝ) := Polynomial.ofFinsupp
      ⟨D_K.support, fun n => (hs_mem n).choose, fun n => by
        simp only [Polynomial.mem_support_iff, ne_eq]
        constructor
        · intro hn
          exact fun hc => hn (by
            have h1 := (hs_mem n).choose_spec
            rw [hc, map_zero] at h1
            have hs0 : ι (s : Polynomial ℝ) ≠ 0 :=
              fun h => (nonZeroDivisors.ne_zero s.2) (hι_inj (by simpa using h))
            exact (mul_eq_zero.mp h1.symm).resolve_left hs0)
        · intro ha
          intro hn
          apply ha
          have h1 := (hs_mem n).choose_spec
          have h2 : ι (hs_mem n).choose = 0 := by simpa [hn] using h1
          exact hι_inj (by simpa using h2)⟩
    have hD_map : D.map ι = Polynomial.C (ι (s : Polynomial ℝ)) * D_K := by
      ext n
      simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      exact (hs_mem n).choose_spec
    have hs_ne : (s : Polynomial ℝ) ≠ 0 := nonZeroDivisors.ne_zero s.2
    have hD_ne : D ≠ 0 := by
      intro h
      apply hDK_ne
      have h1 : Polynomial.C (ι (s : Polynomial ℝ)) * D_K = 0 := by
        rw [← hD_map, h, Polynomial.map_zero]
      have hc0 : Polynomial.C (ι (s : Polynomial ℝ)) ≠ 0 :=
        Polynomial.C_ne_zero.mpr (fun h0 => hs_ne (hι_inj (by simpa using h0)))
      exact (mul_eq_zero.mp h1).resolve_left hc0
    let D₀ : Polynomial (Polynomial ℝ) := D.primPart
    have hD₀_prim : D₀.IsPrimitive := Polynomial.isPrimitive_primPart D
    have hD₀_ne : D₀ ≠ 0 := hD₀_prim.ne_zero
    have hD₀_deg : 1 ≤ D₀.natDegree := by
      have hdeg1 : D₀.natDegree = D.natDegree := Polynomial.natDegree_primPart D
      have hdeg2 : (D.map ι).natDegree = D.natDegree :=
        Polynomial.natDegree_map_eq_of_injective hι_inj _
      have hdeg3 : (Polynomial.C (ι (s : Polynomial ℝ)) * D_K).natDegree = D_K.natDegree := by
        rw [Polynomial.natDegree_C_mul]
        exact fun h0 => hs_ne (hι_inj (by simpa using h0))
      rw [hD_map, hdeg3] at hdeg2
      omega
    have hD₀_nu : ¬ IsUnit D₀ := by
      intro hunit
      obtain ⟨V, hDV⟩ := hunit.exists_right_inv
      have hV_ne : V ≠ 0 := fun h => one_ne_zero (by rw [h, mul_zero] at hDV; exact hDV.symm)
      have hdeg := Polynomial.natDegree_mul hD₀_ne hV_ne
      rw [hDV, Polynomial.natDegree_one] at hdeg
      omega
    have hD₀_map_dvd_DK : D₀.map ι ∣ D_K := by
      have hm : D₀.map ι ∣ D.map ι := Polynomial.map_dvd ι (Polynomial.primPart_dvd D)
      rw [hD_map] at hm
      have hu : IsUnit (Polynomial.C (ι (s : Polynomial ℝ))) :=
        (isUnit_iff_ne_zero.mpr (fun h0 => hs_ne (hι_inj (by simpa using h0)))).map Polynomial.C
      exact hu.dvd_mul_left.mp hm
    have hD₀_f : D₀ ∣ f :=
      hD₀_prim.dvd_of_fraction_map_dvd_fraction_map (hD₀_map_dvd_DK.trans hDK_f)
    have hD₀_g : D₀ ∣ g :=
      hD₀_prim.dvd_of_fraction_map_dvd_fraction_map (hD₀_map_dvd_DK.trans hDK_g)
    exact hD₀_nu (hrel_fg hD₀_f hD₀_g)
  have hU_roots : ∀ p ∈ U, R.eval (p 0 - lam * p 1) = 0 := by
    intro p hpU
    let x : ℝ := p 0 - lam * p 1
    let y : ℝ := p 1
    let ev : Polynomial ℝ →+* ℝ := Polynomial.evalRingHom x
    have h_evR : R.eval x = Polynomial.resultant (f.map ev) (g.map ev) dA dB := by
      change ev R = _
      rw [Polynomial.resultant_map_map]
    have hfev_deg : (f.map ev).natDegree = dA := by
      refine le_antisymm ((Polynomial.natDegree_map_le).trans hf_deg_eq.le) ?_
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_map, hf_coeff]
      simpa [ev] using htopA_ne
    have hgev_deg : (g.map ev).natDegree = dB := by
      refine le_antisymm ((Polynomial.natDegree_map_le).trans hg_deg_eq.le) ?_
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_map, hg_coeff]
      simpa [ev] using htopB_ne
    have hfx_root : (f.map ev).eval y = 0 := by
      rw [toPP_eval A' x y, hshear_eval lam A p]
      exact (hU p hpU).1
    have hgx_root : (g.map ev).eval y = 0 := by
      rw [toPP_eval B' x y, hshear_eval lam B p]
      exact (hU p hpU).2
    have h_lin_f : Polynomial.X - Polynomial.C y ∣ f.map ev :=
      Polynomial.dvd_iff_isRoot.mpr hfx_root
    have h_lin_g : Polynomial.X - Polynomial.C y ∣ g.map ev :=
      Polynomial.dvd_iff_isRoot.mpr hgx_root
    have h_ncop : ¬ IsCoprime (f.map ev) (g.map ev) := by
      intro hcop
      have hunit : IsUnit (Polynomial.X - Polynomial.C y) :=
        hcop.isUnit_of_dvd' h_lin_f h_lin_g
      have hdeg := Polynomial.natDegree_X_sub_C y
      have h0 : (Polynomial.X - Polynomial.C y : Polynomial ℝ).natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hunit
      omega
    rw [h_evR, ← hfev_deg, ← hgev_deg, Polynomial.resultant_eq_zero_iff]
    exact ⟨Or.inl (fun h => hdA_pos.ne (by rw [h, Polynomial.natDegree_zero] at hfev_deg; exact hfev_deg)),
      h_ncop⟩
  let img := U.image (fun p : EuclideanSpace ℝ (Fin 2) => p 0 - lam * p 1)
  have hcard_eq : U.card = img.card := (Finset.card_image_of_injOn hU_inj).symm
  have hsub : img ⊆ R.roots.toFinset := by
    intro x hx
    obtain ⟨p, hpU, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hR_ne]
    exact hU_roots p hpU
  calc
    U.card = img.card := hcard_eq
    _ ≤ R.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ R.roots.card := Multiset.toFinset_card_le R.roots
    _ ≤ R.natDegree := Polynomial.card_roots' R
    _ ≤ dA * dB := hR_deg

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro P Q hP hnotdvd T hT
  exact bezout_relPrime P Q (hP.isRelPrime_iff_not_dvd.mpr hnotdvd) T hT
