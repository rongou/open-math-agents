import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H2_R2_H2_R1

/-!
# Proof of Erdos101.erdos_101.R5.H2.R2.H2.R2.H2.R2.H2

Affine Bézout's theorem in `MvPolynomial (Fin 2) ℝ` with one irreducible factor,
via a generic shear and the Sylvester resultant `Polynomial.resultant`.
-/

open EuclideanGeometry MvPolynomial Polynomial

private noncomputable def fromPolyXY : Polynomial (Polynomial ℝ) →ₐ[ℝ] MvPolynomial (Fin 2) ℝ where
  toRingHom := Polynomial.eval₂RingHom (Polynomial.aeval (R := ℝ) (MvPolynomial.X 0)).toRingHom (MvPolynomial.X 1)
  commutes' r := by simp

private lemma fromPolyXY_apply (P : Polynomial (Polynomial ℝ)) :
    fromPolyXY P = Polynomial.eval₂ (Polynomial.aeval (R := ℝ) (MvPolynomial.X 0)).toRingHom (MvPolynomial.X 1) P :=
  rfl

private noncomputable def toPolyXY : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] Polynomial (Polynomial ℝ) :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X])
    fromPolyXY
    (by
      apply AlgHom.ext
      intro P
      refine Polynomial.induction_on' P (fun p q hp hq => ?_) (fun n a => ?_)
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, map_add] at hp hq ⊢
        rw [hp, hq]
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, fromPolyXY_apply,
          Polynomial.eval₂_monomial, map_mul, map_pow, MvPolynomial.aeval_X,
          Matrix.cons_val_one]
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        congr 1
        refine Polynomial.induction_on' a (fun u v hu hv => ?_) (fun m c => ?_)
        · simp only [map_add] at hu hv ⊢
          rw [hu, hv]
        · rw [← Polynomial.C_mul_X_pow_eq_monomial]
          simp [Polynomial.C_mul, Polynomial.C_pow])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      match i with
      | 0 => simp [fromPolyXY_apply]
      | 1 => simp [fromPolyXY_apply])

private noncomputable def shearAlg (lam : ℝ) : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C lam * MvPolynomial.X 1, MvPolynomial.X 1])
    (MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.C lam * MvPolynomial.X 1, MvPolynomial.X 1])
    (by
      ext i
      match i with
      | 0 => simp
      | 1 => simp)
    (by
      ext i
      match i with
      | 0 => simp
      | 1 => simp)

private lemma natDegree_sylvester_det_le
    (f g : Polynomial (Polynomial ℝ)) (d e : ℕ)
    (hf : ∀ k, (f.coeff k).natDegree ≤ d - k)
    (hg : ∀ k, (g.coeff k).natDegree ≤ e - k) :
    (f.resultant g d e).natDegree ≤ d * e := by
  rw [Polynomial.resultant, Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, ?_⟩
  intro σ _
  have hsmul : ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin (d + e), Polynomial.sylvester f g d e (σ i) i).natDegree ≤
      (∏ i : Fin (d + e), Polynomial.sylvester f g d e (σ i) i).natDegree := by
    rw [zsmul_eq_mul]
    exact Polynomial.natDegree_C_mul_le _ _
  refine hsmul.trans ?_
  by_cases hzero : ∃ i : Fin (d + e), Polynomial.sylvester f g d e (σ i) i = 0
  · rcases hzero with ⟨i, hi⟩
    have hprod0 : (∏ j : Fin (d + e), Polynomial.sylvester f g d e (σ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [hprod0, Polynomial.natDegree_zero]
    exact Nat.zero_le _
  push Not at hzero
  have hprod_le : (∏ i : Fin (d + e), Polynomial.sylvester f g d e (σ i) i).natDegree ≤
      ∑ i : Fin (d + e), (Polynomial.sylvester f g d e (σ i) i).natDegree :=
    Polynomial.natDegree_prod_le _ _
  refine hprod_le.trans ?_
  have hentry : ∀ i : Fin (d + e),
      (Polynomial.sylvester f g d e (σ i) i).natDegree + (σ i).val ≤
        if i.val < d then e + i.val else d + (i.val - d) := by
    intro i
    have hne := hzero i
    rw [Polynomial.sylvester, Matrix.of_apply] at hne ⊢
    induction i using Fin.addCases with
    | left j₁ =>
      simp only [Fin.addCases_left, Fin.coe_castAdd, j₁.isLt, ↓reduceIte] at hne ⊢
      split_ifs at hne ⊢ with hmem
      · rw [Set.mem_Icc] at hmem
        have hdeg := hg ((σ (Fin.castAdd e j₁)).val - j₁.val)
        omega
      · exact absurd rfl hne
    | right j₁ =>
      simp only [Fin.addCases_right, Fin.val_natAdd, show ¬ (d + j₁.val < d) by omega,
        ↓reduceIte, Nat.add_sub_cancel_left] at hne ⊢
      split_ifs at hne ⊢ with hmem
      · rw [Set.mem_Icc] at hmem
        have hdeg := hf ((σ (Fin.natAdd d j₁)).val - j₁.val)
        omega
      · exact absurd rfl hne
  have hsum_le : (∑ i : Fin (d + e), (Polynomial.sylvester f g d e (σ i) i).natDegree) +
      ∑ i : Fin (d + e), (σ i).val ≤
      ∑ i : Fin (d + e), (if i.val < d then e + i.val else d + (i.val - d)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => hentry i)
  have hperm : ∑ i : Fin (d + e), (σ i).val = ∑ i : Fin (d + e), i.val :=
    Equiv.sum_comp σ (fun i : Fin (d + e) => i.val)
  have hrhs_eq : ∑ i : Fin (d + e), (if i.val < d then e + i.val else d + (i.val - d)) =
      d * e + ∑ i : Fin (d + e), i.val := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    have hL : ∑ i : Fin d, (if (Fin.castAdd e i).val < d then e + (Fin.castAdd e i).val
        else d + ((Fin.castAdd e i).val - d)) = d * e + ∑ i : Fin d, i.val := by
      have : ∀ i : Fin d, (if (Fin.castAdd e i).val < d then e + (Fin.castAdd e i).val
          else d + ((Fin.castAdd e i).val - d)) = e + i.val := fun i => by simp [i.isLt]
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    have hR : ∑ i : Fin e, (if (Fin.natAdd d i).val < d then e + (Fin.natAdd d i).val
        else d + ((Fin.natAdd d i).val - d)) = ∑ i : Fin e, (Fin.natAdd d i).val := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [show ¬ (d + i.val < d) by omega]
    rw [hL, hR]
    simp only [Fin.coe_castAdd]
    omega
  rw [hperm, hrhs_eq] at hsum_le
  omega

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R2_H2_R1.H2 := by
  classical
  intro Q P T hQirred hPne0 hcard hvan
  let d := Q.totalDegree
  let e := P.totalDegree
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : Q.totalDegree = 0 := by omega
    have hQc : Q = MvPolynomial.C (Q.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
    have hc0 : Q.coeff 0 ≠ 0 := by
      intro h
      rw [h, map_zero] at hQc
      exact hQirred.ne_zero hQc
    exact hQirred.not_isUnit (hQc ▸ (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
  have he_pos : 1 ≤ e := by
    by_contra h0
    have he0 : P.totalDegree = 0 := by omega
    have hPc : P = MvPolynomial.C (P.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp he0
    have hc0 : P.coeff 0 ≠ 0 := by
      intro h
      rw [h, map_zero] at hPc
      exact hPne0 hPc
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp⟩ := hTne
    have h0' := (hvan p hp).2
    rw [hPc, MvPolynomial.eval_C] at h0'
    exact hc0 h0'
  -- Build the homogeneous top-degree univariate polynomials for Q and P.
  let topPoly : MvPolynomial (Fin 2) ℝ → ℕ → Polynomial ℝ := fun F deg =>
    ∑ m ∈ F.support.filter (fun m => m 0 + m 1 = deg), Polynomial.C (F.coeff m) * Polynomial.X ^ (m 0)
  have htop_ne0 : ∀ (F : MvPolynomial (Fin 2) ℝ), F ≠ 0 → topPoly F F.totalDegree ≠ 0 := by
    intro F hFne0 hzero
    obtain ⟨m₀, hm₀, hm₀_deg⟩ : ∃ m ∈ F.support, m 0 + m 1 = F.totalDegree := by
      have hne : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hFne0
      have hsup : F.totalDegree = F.support.sup (fun s => s.sum fun _ e => e) := rfl
      obtain ⟨m₀, hm₀, hm₀_eq⟩ := Finset.exists_mem_eq_sup F.support hne (fun s => s.sum fun _ e => e)
      refine ⟨m₀, hm₀, ?_⟩
      have hsum : (m₀.sum fun _ e => e) = m₀ 0 + m₀ 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    have hcoeff0 : (topPoly F F.totalDegree).coeff (m₀ 0) = 0 := by rw [hzero, Polynomial.coeff_zero]
    rw [finset_sum_coeff] at hcoeff0
    have hsingle : ∑ m ∈ F.support.filter (fun m => m 0 + m 1 = F.totalDegree),
        (Polynomial.C (F.coeff m) * Polynomial.X ^ (m 0)).coeff (m₀ 0) = F.coeff m₀ := by
      rw [Finset.sum_eq_single m₀]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro m hm hne
        have hm_deg := (Finset.mem_filter.mp hm).2
        have h0ne : m 0 ≠ m₀ 0 := by
          intro h0eq
          apply hne
          ext i
          match i with
          | 0 => exact h0eq
          | 1 => omega
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, h0ne.symm]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨hm₀, hm₀_deg⟩) hnot
    rw [hsingle] at hcoeff0
    exact (MvPolynomial.mem_support_iff.mp hm₀) hcoeff0
  let badT : Finset ℝ := (T ×ˢ T).image (fun pq => (pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1))
  let bad : Finset ℝ := badT ∪ (topPoly Q d).roots.toFinset ∪ (topPoly P e).roots.toFinset
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam ∉ bad := by
    by_cases hne : bad.Nonempty
    · refine ⟨bad.max' hne + 1, fun hm => ?_⟩
      have hle := Finset.le_max' bad _ hm
      linarith
    · exact ⟨0, fun hm => hne ⟨0, hm⟩⟩
  have hlam_T : lam ∉ badT := fun h => hlam (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hlam_Q : (topPoly Q d).eval lam ≠ 0 := by
    intro h0
    apply hlam
    refine Finset.mem_union_left _ (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ?_))
    rw [Polynomial.mem_roots (htop_ne0 Q hQirred.ne_zero), Polynomial.IsRoot.def]
    exact h0
  have hlam_P : (topPoly P e).eval lam ≠ 0 := by
    intro h0
    apply hlam
    refine Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ?_)
    rw [Polynomial.mem_roots (htop_ne0 P hPne0), Polynomial.IsRoot.def]
    exact h0
  -- Key property of toPolyXY (shearAlg lam F): degree bounds, vanishing above deg, and top coefficient.
  have hshear_poly : ∀ (F : MvPolynomial (Fin 2) ℝ) (deg : ℕ), F.totalDegree = deg →
      (∀ k, ((toPolyXY (shearAlg lam F)).coeff k).natDegree ≤ deg - k) ∧
      (∀ k, deg < k → (toPolyXY (shearAlg lam F)).coeff k = 0) ∧
      (toPolyXY (shearAlg lam F)).coeff deg = Polynomial.C ((topPoly F deg).eval lam) := by
    intro F deg hFdeg
    have hcoeff_sum : ∀ k, (toPolyXY (shearAlg lam F)).coeff k =
        ∑ m ∈ F.support, Polynomial.C (F.coeff m) *
          (((Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C lam) * Polynomial.X) ^ (m 0) *
            Polynomial.X ^ (m 1)).coeff k) := by
      intro k
      conv_lhs => rw [F.as_sum]
      simp only [map_sum, Polynomial.finset_sum_coeff]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hmon : toPolyXY (shearAlg lam (MvPolynomial.monomial m (F.coeff m))) =
          Polynomial.C (Polynomial.C (F.coeff m)) *
            ((Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C lam) * Polynomial.X) ^ (m 0) *
              Polynomial.X ^ (m 1)) := by
        rw [MvPolynomial.monomial_eq, map_mul, map_mul,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
        simp [shearAlg, toPolyXY]
      rw [hmon, Polynomial.coeff_C_mul]
    have hterm_coeff : ∀ (a b k : ℕ),
        (((Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C lam) * Polynomial.X) ^ a *
          Polynomial.X ^ b).coeff k) =
          if b ≤ k ∧ k ≤ a + b then
            Polynomial.C ((Nat.choose a (k - b) : ℝ) * lam ^ (k - b)) * Polynomial.X ^ (a + b - k)
          else 0 := by
      intro a b k
      rw [add_comm (Polynomial.C Polynomial.X), add_pow, Finset.sum_mul, Polynomial.finset_sum_coeff]
      have hterm_eq : ∀ j : ℕ,
          ((Polynomial.C (Polynomial.C lam) * Polynomial.X) ^ j * (Polynomial.C Polynomial.X) ^ (a - j) *
            ((Nat.choose a j : ℕ) : Polynomial (Polynomial ℝ)) * Polynomial.X ^ b) =
          Polynomial.C (Polynomial.C ((Nat.choose a j : ℝ) * lam ^ j) * Polynomial.X ^ (a - j)) *
            Polynomial.X ^ (j + b) := by
        intro j
        simp only [mul_pow, Polynomial.C_mul, Polynomial.C_pow, map_natCast, pow_add]
        ring
      simp_rw [hterm_eq, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with hrange
      · rw [Finset.sum_eq_single (k - b)]
        · have hadd : k - b + b = k := by omega
          have hsub : a - (k - b) = a + b - k := by omega
          simp [hadd, hsub]
        · intro j _ hne
          have : k ≠ j + b := by omega
          simp [this]
        · intro hnot; rw [Finset.mem_range] at hnot; omega
      · refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_range] at hj
        have : k ≠ j + b := by omega
        simp [this]
    refine ⟨?_, ?_, ?_⟩
    · intro k
      rw [hcoeff_sum k]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun m hm => ?_⟩
      have hm_le : m 0 + m 1 ≤ deg := by
        rw [← hFdeg]
        have hle := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
      dsimp only [Function.comp_apply]
      rw [hterm_coeff (m 0) (m 1) k]
      split_ifs with hr
      · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        rw [Polynomial.natDegree_X_pow]
        omega
      · simp
    · intro k hk
      rw [hcoeff_sum k]
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm_le : m 0 + m 1 ≤ deg := by
        rw [← hFdeg]
        have hle := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
      rw [hterm_coeff (m 0) (m 1) k]
      have hnot : ¬ (m 1 ≤ k ∧ k ≤ m 0 + m 1) := by omega
      simp [hnot]
    · rw [hcoeff_sum deg]
      simp only [topPoly, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, map_sum]
      rw [← Finset.sum_filter_add_sum_filter_not F.support (fun m => m 0 + m 1 = deg)]
      have hrest0 : ∑ m ∈ F.support.filter (fun m => ¬ (m 0 + m 1 = deg)),
          Polynomial.C (F.coeff m) *
            (((Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C lam) * Polynomial.X) ^ (m 0) *
              Polynomial.X ^ (m 1)).coeff deg) = 0 := by
        refine Finset.sum_eq_zero fun m hm => ?_
        have hm_supp := (Finset.mem_filter.mp hm).1
        have hm_ne := (Finset.mem_filter.mp hm).2
        have hm_le : m 0 + m 1 ≤ deg := by
          rw [← hFdeg]
          have hle := MvPolynomial.le_totalDegree hm_supp
          rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
        rw [hterm_coeff (m 0) (m 1) deg]
        have hnot : ¬ (m 1 ≤ deg ∧ deg ≤ m 0 + m 1) := by omega
        simp [hnot]
      rw [hrest0, add_zero]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_eq := (Finset.mem_filter.mp hm).2
      rw [hterm_coeff (m 0) (m 1) deg]
      have hr : m 1 ≤ deg ∧ deg ≤ m 0 + m 1 := by omega
      have hsub1 : deg - m 1 = m 0 := by omega
      have hsub2 : m 0 + m 1 - deg = 0 := by omega
      simp [hr, hsub1, hsub2]
  let f := toPolyXY (shearAlg lam Q)
  let g := toPolyXY (shearAlg lam P)
  obtain ⟨hf_deg_le, hf_gt0, hf_top⟩ := hshear_poly Q d rfl
  obtain ⟨hg_deg_le, hg_gt0, hg_top⟩ := hshear_poly P e rfl
  have hf_natDeg : f.natDegree = d := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hf_gt0
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hf_top]
      exact Polynomial.C_ne_zero.mpr hlam_Q
  have hg_natDeg : g.natDegree = e := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hg_gt0
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hg_top]
      exact Polynomial.C_ne_zero.mpr hlam_P
  -- Evaluation identity: ((toPolyXY (shearAlg lam F)).map (evalRingHom x0)).eval y0 = eval ![x0 + lam * y0, y0] F.
  have heval_eq : ∀ (F : MvPolynomial (Fin 2) ℝ) (p : ℝ²),
      ((toPolyXY (shearAlg lam F)).map (Polynomial.evalRingHom (p 0 - lam * p 1))).eval (p 1) =
        MvPolynomial.eval (fun i => p i) F := by
    intro F p
    let x0 := p 0 - lam * p 1
    let y0 := p 1
    let lhsHom : MvPolynomial (Fin 2) ℝ →+* ℝ :=
      (Polynomial.evalRingHom y0).comp
        ((Polynomial.mapRingHom (Polynomial.evalRingHom x0)).comp
          (toPolyXY.toRingHom.comp (shearAlg lam).toRingHom))
    let rhsHom : MvPolynomial (Fin 2) ℝ →+* ℝ := MvPolynomial.eval (fun i => p i)
    change lhsHom F = rhsHom F
    have hEq : lhsHom = rhsHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [lhsHom, rhsHom, shearAlg, toPolyXY]
      · intro i
        match i with
        | 0 => simp [lhsHom, rhsHom, shearAlg, toPolyXY, x0, y0]
        | 1 => simp [lhsHom, rhsHom, shearAlg, toPolyXY, x0, y0]
    rw [hEq]
  -- Form resultant R ∈ ℝ[X].
  let R : Polynomial ℝ := f.resultant g d e
  have hR_deg : R.natDegree ≤ d * e := natDegree_sylvester_det_le f g d e hf_deg_le hg_deg_le
  -- R vanishes at x0 = p 0 - lam * p 1 for every p ∈ T.
  have hR_van : ∀ p ∈ T, R.eval (p 0 - lam * p 1) = 0 := by
    intro p hp
    let x0 := p 0 - lam * p 1
    let ev := Polynomial.evalRingHom x0
    have hmap : R.eval x0 = (f.map ev).resultant (g.map ev) d e := by
      change ev (f.resultant g d e) = _
      exact (Polynomial.resultant_map_map f g d e ev).symm
    rw [hmap]
    have hfd : (f.map ev).natDegree = d := by
      apply le_antisymm
      · exact Polynomial.natDegree_map_le.trans hf_natDeg.le
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_map, hf_top]
        simpa [ev] using hlam_Q
    have hge : (g.map ev).natDegree = e := by
      apply le_antisymm
      · exact Polynomial.natDegree_map_le.trans hg_natDeg.le
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_map, hg_top]
        simpa [ev] using hlam_P
    rw [← hfd, ← hge, Polynomial.resultant_eq_zero_iff]
    refine ⟨Or.inl (by intro h0; rw [h0, Polynomial.natDegree_zero] at hfd; omega), ?_⟩
    intro hcop
    rcases hcop with ⟨a, b, hab⟩
    have hf0 : (f.map ev).eval (p 1) = 0 := by
      rw [heval_eq Q p]; exact (hvan p hp).1
    have hg0 : (g.map ev).eval (p 1) = 0 := by
      rw [heval_eq P p]; exact (hvan p hp).2
    have h1 := congrArg (Polynomial.eval (p 1)) hab
    simp [hf0, hg0] at h1
  -- Injection p ↦ p 0 - lam * p 1 on T forces R = 0.
  have hproj_inj : Set.InjOn (fun p : ℝ² => p 0 - lam * p 1) (T : Set ℝ²) := by
    intro p hp q hq hEq
    have hpT := Finset.mem_coe.mp hp
    have hqT := Finset.mem_coe.mp hq
    by_cases h1 : p 1 = q 1
    · ext i
      match i with
      | 0 => dsimp only at hEq; rw [h1] at hEq; linarith
      | 1 => exact h1
    · exfalso
      apply hlam_T
      refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hpT, hqT⟩, ?_⟩
      dsimp only at hEq ⊢
      have hne : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
      exact (div_eq_iff hne).mpr (by linarith)
  have hR_zero : R = 0 := by
    by_contra hRne0
    let Xset : Finset ℝ := T.image (fun p => p 0 - lam * p 1)
    have hXcard : Xset.card = T.card := Finset.card_image_of_injOn hproj_inj
    have hXsub : Xset ⊆ R.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hRne0).mpr (hR_van p hp))
    have hle : Xset.card ≤ R.natDegree := by
      calc Xset.card ≤ R.roots.toFinset.card := Finset.card_le_card hXsub
        _ ≤ R.roots.card := Multiset.toFinset_card_le R.roots
        _ ≤ R.natDegree := Polynomial.card_roots' R
    have hTle : T.card ≤ d * e := hXcard ▸ hle.trans hR_deg
    exact absurd hTle (not_le.mpr hcard)
  -- Pull back R = 0 via RatFunc ℝ and Gauss's lemma to obtain Q ∣ P.
  let alg : Polynomial ℝ →+* FractionRing (Polynomial ℝ) := algebraMap _ _
  have halg_inj : Function.Injective alg := IsFractionRing.injective (Polynomial ℝ) _
  let cQ := (topPoly Q d).eval lam
  let fM : Polynomial (Polynomial ℝ) := Polynomial.C (Polynomial.C cQ⁻¹) * f
  have hfM_monic : fM.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    have hdegM : fM.natDegree = d := by
      dsimp only [fM]
      rw [Polynomial.natDegree_C_mul (Polynomial.C_ne_zero.mpr (inv_ne_zero hlam_Q)), hf_natDeg]
    rw [hdegM]
    dsimp only [fM]
    rw [Polynomial.coeff_C_mul, hf_top, ← Polynomial.C_mul, inv_mul_cancel₀ hlam_Q, map_one]
  have hf_irred : Irreducible f := by
    have h1 : Irreducible (shearAlg lam Q) :=
      (MulEquiv.irreducible_iff (shearAlg lam).toMulEquiv).mpr hQirred
    exact (MulEquiv.irreducible_iff toPolyXY.toMulEquiv).mpr h1
  have hfM_irred : Irreducible fM := by
    have hu : IsUnit (Polynomial.C (Polynomial.C cQ⁻¹) : Polynomial (Polynomial ℝ)) :=
      (isUnit_iff_ne_zero.mpr (inv_ne_zero hlam_Q)).map (Polynomial.C.comp Polynomial.C)
    exact (associated_unit_mul_left f _ hu).symm.irreducible hf_irred
  have hfM_map_irred : Irreducible (fM.map alg) :=
    (hfM_monic.irreducible_iff_irreducible_map_fraction_map).mp hfM_irred
  have hresK : (f.map alg).resultant (g.map alg) d e = 0 := by
    rw [Polynomial.resultant_map_map, show f.resultant g d e = R from rfl, hR_zero, map_zero]
  have hfdK : (f.map alg).natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective halg_inj, hf_natDeg]
  have hgeK : (g.map alg).natDegree = e := by
    rw [Polynomial.natDegree_map_eq_of_injective halg_inj, hg_natDeg]
  have hnot_cop : ¬ IsCoprime (f.map alg) (g.map alg) := by
    rw [← hfdK, ← hgeK, Polynomial.resultant_eq_zero_iff] at hresK
    exact hresK.2
  have hnot_copM : ¬ IsCoprime (fM.map alg) (g.map alg) := by
    intro hcop
    apply hnot_cop
    have hu : IsUnit (Polynomial.C (alg (Polynomial.C cQ⁻¹))) := by
      apply Polynomial.isUnit_C.mpr
      exact isUnit_iff_ne_zero.mpr (by intro h0; exact (inv_ne_zero hlam_Q) (Polynomial.C_eq_zero.mp (halg_inj (by simpa using h0))))
    have hmapM : fM.map alg = Polynomial.C (alg (Polynomial.C cQ⁻¹)) * f.map alg := by
      dsimp only [fM]
      rw [Polynomial.map_mul, Polynomial.map_C]
    rw [hmapM] at hcop
    exact (isCoprime_mul_unit_left_left hu _ _).mp hcop
  have hfM_dvd_K : fM.map alg ∣ g.map alg := by
    by_contra hndvd
    exact hnot_copM (hfM_map_irred.coprime_iff_not_dvd.mpr hndvd)
  let cP := (topPoly P e).eval lam
  let gM : Polynomial (Polynomial ℝ) := Polynomial.C (Polynomial.C cP⁻¹) * g
  have hgM_monic : gM.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    have hdegM : gM.natDegree = e := by
      dsimp only [gM]
      rw [Polynomial.natDegree_C_mul (Polynomial.C_ne_zero.mpr (inv_ne_zero hlam_P)), hg_natDeg]
    rw [hdegM]
    dsimp only [gM]
    rw [Polynomial.coeff_C_mul, hg_top, ← Polynomial.C_mul, inv_mul_cancel₀ hlam_P, map_one]
  have hfM_dvd_gMK : fM.map alg ∣ gM.map alg := by
    have hgM_map : gM.map alg = Polynomial.C (alg (Polynomial.C cP⁻¹)) * g.map alg := by
      dsimp only [gM]; rw [Polynomial.map_mul, Polynomial.map_C]
    rw [hgM_map]
    exact dvd_mul_of_dvd_right hfM_dvd_K _
  have hfM_dvd_gM : fM ∣ gM :=
    (Polynomial.Monic.dvd_iff_fraction_map_dvd_fraction_map (K := FractionRing (Polynomial ℝ)) hgM_monic hfM_monic).mp hfM_dvd_gMK
  have hf_dvd_g : f ∣ g := by
    rcases hfM_dvd_gM with ⟨h, hh⟩
    refine ⟨Polynomial.C (Polynomial.C (cP * cQ⁻¹)) * h, ?_⟩
    have hmul : Polynomial.C (Polynomial.C cP) * gM = g := by
      dsimp only [gM]
      rw [← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul, mul_inv_cancel₀ hlam_P, map_one, map_one, one_mul]
    rw [← hmul, hh]
    dsimp only [fM]
    simp only [Polynomial.C_mul]
    ring
  rcases hf_dvd_g with ⟨h, hh⟩
  refine ⟨(shearAlg lam).symm (toPolyXY.symm h), ?_⟩
  have h1 := congrArg (fun x => (shearAlg lam).symm (toPolyXY.symm x)) hh
  simpa [f, g] using h1
