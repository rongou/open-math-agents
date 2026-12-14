import OMAStatements.S_mo_203402

open OMA.S_mo_203402

namespace OMA_mo_203402_Proof

noncomputable def dx (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (1, 0)
noncomputable def dy (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (0, 1)

lemma contDiff_dx {F : ℝ × ℝ → ℝ} {n : ℕ} (hF : ContDiff ℝ (n + 1) F) :
    ContDiff ℝ n (dx F) := by
  have h1 : ContDiff ℝ n (fderiv ℝ F) := hF.fderiv_right (by norm_cast)
  exact h1.clm_apply contDiff_const

lemma contDiff_dy {F : ℝ × ℝ → ℝ} {n : ℕ} (hF : ContDiff ℝ (n + 1) F) :
    ContDiff ℝ n (dy F) := by
  have h1 : ContDiff ℝ n (fderiv ℝ F) := hF.fderiv_right (by norm_cast)
  exact h1.clm_apply contDiff_const

lemma fderiv_apply_eq {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (p v w : ℝ × ℝ) :
    fderiv ℝ (fun q => fderiv ℝ F q v) p w = fderiv ℝ (fderiv ℝ F) p w v := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) p
  have h2 : HasFDerivAt (fun q => fderiv ℝ F q v)
      ((fderiv ℝ (fderiv ℝ F) p).flip v) p := by
    have := h1.hasFDerivAt.clm_apply (hasFDerivAt_const v p)
    simpa using this
  rw [h2.fderiv]
  rfl

lemma dy_dx_eq_dx_dy {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (p : ℝ × ℝ) :
    dy (dx F) p = dx (dy F) p := by
  unfold dx dy
  rw [fderiv_apply_eq hF p (1, 0) (0, 1), fderiv_apply_eq hF p (0, 1) (1, 0)]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)

lemma dx_const (c : ℝ) (p : ℝ × ℝ) : dx (fun _ => c) p = 0 := by
  simp [dx]

lemma dy_const (c : ℝ) (p : ℝ × ℝ) : dy (fun _ => c) p = 0 := by
  simp [dy]

lemma dx_add {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    dx (fun q => F q + G q) p = dx F p + dx G p := by
  unfold dx
  have h := (hF.hasFDerivAt.add hG.hasFDerivAt).fderiv
  change fderiv ℝ (F + G) p (1, 0) = _
  rw [h]; rfl

lemma dy_add {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    dy (fun q => F q + G q) p = dy F p + dy G p := by
  unfold dy
  have h := (hF.hasFDerivAt.add hG.hasFDerivAt).fderiv
  change fderiv ℝ (F + G) p (0, 1) = _
  rw [h]; rfl

lemma dx_sub {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    dx (fun q => F q - G q) p = dx F p - dx G p := by
  unfold dx
  have h := (hF.hasFDerivAt.sub hG.hasFDerivAt).fderiv
  change fderiv ℝ (F - G) p (1, 0) = _
  rw [h]; rfl

lemma dy_sub {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    dy (fun q => F q - G q) p = dy F p - dy G p := by
  unfold dy
  have h := (hF.hasFDerivAt.sub hG.hasFDerivAt).fderiv
  change fderiv ℝ (F - G) p (0, 1) = _
  rw [h]; rfl

lemma dx_mul {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    dx (fun q => F q * G q) p = dx F p * G p + F p * dx G p := by
  unfold dx
  have h := (hF.hasFDerivAt.mul hG.hasFDerivAt).fderiv
  change fderiv ℝ (F * G) p (1, 0) = _
  rw [h]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma dy_mul {F G : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) (hG : DifferentiableAt ℝ G p) :
    dy (fun q => F q * G q) p = dy F p * G p + F p * dy G p := by
  unfold dy
  have h := (hF.hasFDerivAt.mul hG.hasFDerivAt).fderiv
  change fderiv ℝ (F * G) p (0, 1) = _
  rw [h]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

lemma dx_comp {h : ℝ → ℝ} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hh : DifferentiableAt ℝ h (u p)) (hu : DifferentiableAt ℝ u p) :
    dx (fun q => h (u q)) p = deriv h (u p) * dx u p := by
  unfold dx
  have hcomp := (hh.hasDerivAt.comp_hasFDerivAt p hu.hasFDerivAt).fderiv
  change fderiv ℝ (h ∘ u) p (1, 0) = _
  rw [hcomp]
  simp

lemma dy_comp {h : ℝ → ℝ} {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hh : DifferentiableAt ℝ h (u p)) (hu : DifferentiableAt ℝ u p) :
    dy (fun q => h (u q)) p = deriv h (u p) * dy u p := by
  unfold dy
  have hcomp := (hh.hasDerivAt.comp_hasFDerivAt p hu.hasFDerivAt).fderiv
  change fderiv ℝ (h ∘ u) p (0, 1) = _
  rw [hcomp]
  simp

lemma dx_fst_comp {h : ℝ → ℝ} {p : ℝ × ℝ} (hh : DifferentiableAt ℝ h p.1) :
    dx (fun q : ℝ × ℝ => h q.1) p = deriv h p.1 := by
  rw [dx_comp hh differentiableAt_fst]
  unfold dx
  rw [hasFDerivAt_fst.fderiv]
  simp

lemma dy_fst_comp {h : ℝ → ℝ} {p : ℝ × ℝ} (hh : DifferentiableAt ℝ h p.1) :
    dy (fun q : ℝ × ℝ => h q.1) p = 0 := by
  rw [dy_comp hh differentiableAt_fst]
  unfold dy
  rw [hasFDerivAt_fst.fderiv]
  simp

lemma warp_pos (x : ℝ) : 0 < warp x := by
  unfold warp
  linarith [Real.neg_one_le_cos x]

lemma warp_ne_zero (x : ℝ) : warp x ≠ 0 := ne_of_gt (warp_pos x)

lemma contDiff_warp : ContDiff ℝ ⊤ warp :=
  contDiff_const.add Real.contDiff_cos

lemma hasDerivAt_warp (x : ℝ) : HasDerivAt warp (-Real.sin x) x := by
  have h : HasDerivAt (fun t => (2 : ℝ) + Real.cos t) (0 + -Real.sin x) x :=
    (hasDerivAt_const x (2 : ℝ)).add (Real.hasDerivAt_cos x)
  rw [zero_add] at h
  exact h

lemma deriv_warp (x : ℝ) : deriv warp x = -Real.sin x :=
  (hasDerivAt_warp x).deriv

lemma deriv_deriv_warp (x : ℝ) : deriv (deriv warp) x = -Real.cos x := by
  have hfun : deriv warp = fun t => -Real.sin t := funext deriv_warp
  rw [hfun]
  exact (Real.hasDerivAt_sin x).neg.deriv

noncomputable def hWarp (x : ℝ) : ℝ := deriv warp x / warp x

lemma contDiff_hWarp : ContDiff ℝ ⊤ hWarp := by
  unfold hWarp
  have h1 : ContDiff ℝ ⊤ (deriv warp) := by
    have : deriv warp = fun t => -Real.sin t := funext deriv_warp
    rw [this]
    exact Real.contDiff_sin.neg
  exact h1.div contDiff_warp warp_ne_zero

lemma deriv_hWarp (x : ℝ) :
    deriv hWarp x = deriv (deriv warp) x / warp x - (hWarp x) ^ 2 := by
  have h1 : HasDerivAt (deriv warp) (deriv (deriv warp) x) x := by
    rw [deriv_deriv_warp]
    have hfun : deriv warp = fun t => -Real.sin t := funext deriv_warp
    rw [hfun]
    exact (Real.hasDerivAt_sin x).neg
  have h2 : HasDerivAt warp (deriv warp x) x := by
    rw [deriv_warp]
    exact hasDerivAt_warp x
  have h3 : HasDerivAt hWarp
      ((deriv (deriv warp) x * warp x - deriv warp x * deriv warp x) / warp x ^ 2) x :=
    h1.div h2 (warp_ne_zero x)
  rw [h3.deriv]
  unfold hWarp
  field_simp [warp_ne_zero x]

lemma isometry_preserves_curvature (φ : LorentzIsometry) (p : ℝ × ℝ) :
    Real.cos (φ.toFun p).1 / warp (φ.toFun p).1 = Real.cos p.1 / warp p.1 := by
  set u : ℝ × ℝ → ℝ := fun q => (φ.toFun q).1
  set v : ℝ × ℝ → ℝ := fun q => (φ.toFun q).2
  have hu : ContDiff ℝ 3 u := contDiff_fst.comp φ.contDiff_toFun
  have hv : ContDiff ℝ 3 v := contDiff_snd.comp φ.contDiff_toFun
  have hφ_eq : ∀ q w, fderiv ℝ φ.toFun q w = (fderiv ℝ u q w, fderiv ℝ v q w) := by
    intro q w
    have h1 : HasFDerivAt u (ContinuousLinearMap.fst ℝ ℝ ℝ |>.comp (fderiv ℝ φ.toFun q)) q :=
      (hasFDerivAt_fst).comp q (φ.contDiff_toFun.differentiable (by norm_num) q).hasFDerivAt
    have h2 : HasFDerivAt v (ContinuousLinearMap.snd ℝ ℝ ℝ |>.comp (fderiv ℝ φ.toFun q)) q :=
      (hasFDerivAt_snd).comp q (φ.contDiff_toFun.differentiable (by norm_num) q).hasFDerivAt
    rw [h1.fderiv, h2.fderiv]
    rfl
  -- Pullback equations at every point q
  have hE1 : ∀ q, (dx u q) ^ 2 - (warp (u q)) ^ 2 * (dx v q) ^ 2 = 1 := by
    intro q
    have h := φ.preserves_metric q (1, 0) (1, 0)
    simp only [lorentzMetric, hφ_eq] at h
    dsimp [dx, u]
    nlinarith
  have hE2 : ∀ q, dx u q * dy u q - (warp (u q)) ^ 2 * (dx v q * dy v q) = 0 := by
    intro q
    have h := φ.preserves_metric q (1, 0) (0, 1)
    simp only [lorentzMetric, hφ_eq] at h
    dsimp [dx, dy, u]
    linarith
  have hE3 : ∀ q, (dy u q) ^ 2 - (warp (u q)) ^ 2 * (dy v q) ^ 2 = -(warp q.1) ^ 2 := by
    intro q
    have h := φ.preserves_metric q (0, 1) (0, 1)
    simp only [lorentzMetric, hφ_eq] at h
    dsimp [dy, u]
    nlinarith
  -- Moving frame variables A, B
  set A : ℝ × ℝ → ℝ := dx u
  set B : ℝ × ℝ → ℝ := fun q => warp (u q) * dx v q
  have hA_cd : ContDiff ℝ 2 A := contDiff_dx hu
  have hB_cd : ContDiff ℝ 2 B :=
    ((contDiff_warp.of_le le_top).comp (hu.of_le (by norm_num))).mul (contDiff_dx hv)
  have hAB : ∀ q, (A q) ^ 2 - (B q) ^ 2 = 1 := by
    intro q
    have := hE1 q
    dsimp [A, B]
    linarith
  -- Determinant ε(q) ∈ {1, -1} is continuous on connected ℝ × ℝ, hence constant
  set epsFun : ℝ × ℝ → ℝ :=
    fun q => (A q * (warp (u q) * dy v q) - B q * dy u q) / warp q.1
  have heps_sq : ∀ q, (epsFun q) ^ 2 = 1 := by
    intro q
    have h1 := hE1 q
    have h2 := hE2 q
    have h3 := hE3 q
    have hw : warp q.1 ≠ 0 := warp_ne_zero q.1
    dsimp [epsFun, A, B]
    field_simp [hw]
    nlinarith
  have heps_cont : Continuous epsFun := by
    have hnum : Continuous (fun q => A q * (warp (u q) * dy v q) - B q * dy u q) :=
      (hA_cd.continuous.mul
        ((contDiff_warp.continuous.comp hu.continuous).mul (contDiff_dy hv).continuous)).sub
        (hB_cd.continuous.mul (contDiff_dy hu).continuous)
    exact hnum.div (contDiff_warp.continuous.comp continuous_fst) (fun q => warp_ne_zero q.1)
  have heps_const : ∀ q, epsFun q = epsFun p := by
    intro q
    have hrange : ∀ r, epsFun r = 1 ∨ epsFun r = -1 := fun r => sq_eq_one_iff.mp (heps_sq r)
    have hconn : IsPreconnected (Set.univ : Set (ℝ × ℝ)) := isPreconnected_univ
    have himg := hconn.image epsFun heps_cont.continuousOn
    by_contra hne
    rcases hrange q with hq | hq <;> rcases hrange p with hp | hp
    · exact hne (hq.trans hp.symm)
    · have h0 : (0 : ℝ) ∈ epsFun '' Set.univ :=
        himg.Icc_subset ⟨p, Set.mem_univ p, hp⟩ ⟨q, Set.mem_univ q, hq⟩ (by constructor <;> norm_num)
      rcases h0 with ⟨r, _, hr⟩
      rcases hrange r with hr1 | hr1 <;> linarith
    · have h0 : (0 : ℝ) ∈ epsFun '' Set.univ :=
        himg.Icc_subset ⟨q, Set.mem_univ q, hq⟩ ⟨p, Set.mem_univ p, hp⟩ (by constructor <;> norm_num)
      rcases h0 with ⟨r, _, hr⟩
      rcases hrange r with hr1 | hr1 <;> linarith
    · exact hne (hq.trans hp.symm)
  set ε : ℝ := epsFun p
  have hε_sq : ε ^ 2 = 1 := heps_sq p
  have hε_ne : ε ≠ 0 := by intro h; rw [h] at hε_sq; norm_num at hε_sq
  have hdy_u : ∀ q, dy u q = ε * warp q.1 * B q := by
    intro q
    have h1 := hAB q
    have h2 := hE2 q
    have h3 : A q * (warp (u q) * dy v q) - B q * dy u q = ε * warp q.1 := by
      have := heps_const q
      dsimp [epsFun] at this
      exact (div_eq_iff (warp_ne_zero q.1)).mp this
    have h2' : A q * dy u q - B q * (warp (u q) * dy v q) = 0 := by
      dsimp [A, B]; linarith
    have hid : (A q ^ 2 - B q ^ 2) * dy u q =
        B q * (A q * (warp (u q) * dy v q) - B q * dy u q) +
        A q * (A q * dy u q - B q * (warp (u q) * dy v q)) := by ring
    rw [h1, h3, h2'] at hid
    linarith
  have hdy_v : ∀ q, warp (u q) * dy v q = ε * warp q.1 * A q := by
    intro q
    have h1 := hAB q
    have h2 := hE2 q
    have h3 : A q * (warp (u q) * dy v q) - B q * dy u q = ε * warp q.1 := by
      have := heps_const q
      dsimp [epsFun] at this
      exact (div_eq_iff (warp_ne_zero q.1)).mp this
    have h2' : A q * dy u q - B q * (warp (u q) * dy v q) = 0 := by
      dsimp [A, B]; linarith
    have hid : (A q ^ 2 - B q ^ 2) * (warp (u q) * dy v q) =
        A q * (A q * (warp (u q) * dy v q) - B q * dy u q) +
        B q * (A q * dy u q - B q * (warp (u q) * dy v q)) := by ring
    rw [h1, h3, h2'] at hid
    linarith
  -- Connection 1-form components α, β
  set α : ℝ × ℝ → ℝ := fun q => A q * dx B q - B q * dx A q
  set β : ℝ × ℝ → ℝ := fun q => A q * dy B q - B q * dy A q
  have hA_diff : ∀ q, DifferentiableAt ℝ A q := fun q => hA_cd.differentiable (by norm_num) q
  have hB_diff : ∀ q, DifferentiableAt ℝ B q := fun q => hB_cd.differentiable (by norm_num) q
  have hu_diff : ∀ q, DifferentiableAt ℝ u q := fun q => hu.differentiable (by norm_num) q
  have hv_diff : ∀ q, DifferentiableAt ℝ v q := fun q => hv.differentiable (by norm_num) q
  have hdxA : ∀ q, dx A q = B q * α q := by
    intro q
    have hdiff : dx (fun r => (A r) * (A r) - (B r) * (B r)) q = 0 := by
      have hconst : (fun r => (A r) * (A r) - (B r) * (B r)) = fun _ => (1 : ℝ) := by
        ext r; have := hAB r; linarith
      rw [hconst, dx_const]
    rw [dx_sub (F := fun r => A r * A r) (G := fun r => B r * B r)
          ((hA_diff q).mul (hA_diff q)) ((hB_diff q).mul (hB_diff q)),
        dx_mul (hA_diff q) (hA_diff q), dx_mul (hB_diff q) (hB_diff q)] at hdiff
    have h1 := hAB q
    dsimp [α]
    linear_combination -dx A q * h1 + (A q / 2) * hdiff
  have hdxB : ∀ q, dx B q = A q * α q := by
    intro q
    have hdiff : dx (fun r => (A r) * (A r) - (B r) * (B r)) q = 0 := by
      have hconst : (fun r => (A r) * (A r) - (B r) * (B r)) = fun _ => (1 : ℝ) := by
        ext r; have := hAB r; linarith
      rw [hconst, dx_const]
    rw [dx_sub (F := fun r => A r * A r) (G := fun r => B r * B r)
          ((hA_diff q).mul (hA_diff q)) ((hB_diff q).mul (hB_diff q)),
        dx_mul (hA_diff q) (hA_diff q), dx_mul (hB_diff q) (hB_diff q)] at hdiff
    have h1 := hAB q
    dsimp [α]
    linear_combination -dx B q * h1 + (B q / 2) * hdiff
  have hdyA : ∀ q, dy A q = B q * β q := by
    intro q
    have hdiff : dy (fun r => (A r) * (A r) - (B r) * (B r)) q = 0 := by
      have hconst : (fun r => (A r) * (A r) - (B r) * (B r)) = fun _ => (1 : ℝ) := by
        ext r; have := hAB r; linarith
      rw [hconst, dy_const]
    rw [dy_sub (F := fun r => A r * A r) (G := fun r => B r * B r)
          ((hA_diff q).mul (hA_diff q)) ((hB_diff q).mul (hB_diff q)),
        dy_mul (hA_diff q) (hA_diff q), dy_mul (hB_diff q) (hB_diff q)] at hdiff
    have h1 := hAB q
    dsimp [β]
    linear_combination -dy A q * h1 + (A q / 2) * hdiff
  have hdyB : ∀ q, dy B q = A q * β q := by
    intro q
    have hdiff : dy (fun r => (A r) * (A r) - (B r) * (B r)) q = 0 := by
      have hconst : (fun r => (A r) * (A r) - (B r) * (B r)) = fun _ => (1 : ℝ) := by
        ext r; have := hAB r; linarith
      rw [hconst, dy_const]
    rw [dy_sub (F := fun r => A r * A r) (G := fun r => B r * B r)
          ((hA_diff q).mul (hA_diff q)) ((hB_diff q).mul (hB_diff q)),
        dy_mul (hA_diff q) (hA_diff q), dy_mul (hB_diff q) (hB_diff q)] at hdiff
    have h1 := hAB q
    dsimp [β]
    linear_combination -dy B q * h1 + (B q / 2) * hdiff
  -- Torsion-free equations from u_xy = u_yx and v_xy = v_yx
  have htors1 : ∀ q, B q * β q = ε * deriv warp q.1 * B q + ε * warp q.1 * A q * α q := by
    intro q
    have hsym : dy (dx u) q = dx (dy u) q := dy_dx_eq_dx_dy (hu.of_le (by norm_num)) q
    have hdyu_fun : dy u = fun r => (ε * warp r.1) * B r := funext hdy_u
    rw [hdyu_fun] at hsym
    have hw_diff : DifferentiableAt ℝ (fun r : ℝ × ℝ => ε * warp r.1) q :=
      (differentiableAt_const ε).mul
        ((contDiff_warp.differentiable (by simp) q.1).comp q differentiableAt_fst)
    rw [dx_mul hw_diff (hB_diff q)] at hsym
    have hdxw : dx (fun r : ℝ × ℝ => ε * warp r.1) q = ε * deriv warp q.1 := by
      rw [dx_mul (F := fun _ => ε) (G := fun r => warp r.1) (differentiableAt_const ε)
        ((contDiff_warp.differentiable (by simp) q.1).comp q differentiableAt_fst),
        dx_const, zero_mul, zero_add, dx_fst_comp (contDiff_warp.differentiable (by simp) q.1)]
    rw [hdxw] at hsym
    have h1 := hdyA q
    have h2 := hdxB q
    dsimp [A] at h1
    rw [h1, h2] at hsym
    linarith
  have htors2 : ∀ q,
      A q * β q - ε * deriv warp q.1 * A q - ε * warp q.1 * B q * α q =
        -ε * warp q.1 * hWarp (u q) := by
    intro q
    have hsym : dy (dx v) q = dx (dy v) q := dy_dx_eq_dx_dy (hv.of_le (by norm_num)) q
    have hwu_diff : DifferentiableAt ℝ (fun r => warp (u r)) q :=
      (contDiff_warp.differentiable (by simp) (u q)).comp q (hu_diff q)
    have hdxv_diff : DifferentiableAt ℝ (dx v) q :=
      (contDiff_dx hv).differentiable (by norm_num) q
    have hdyv_diff : DifferentiableAt ℝ (dy v) q :=
      (contDiff_dy hv).differentiable (by norm_num) q
    have h1 : dy B q = deriv warp (u q) * dy u q * dx v q + warp (u q) * dy (dx v) q := by
      dsimp [B]
      rw [dy_mul hwu_diff hdxv_diff, dy_comp (contDiff_warp.differentiable (by simp) (u q)) (hu_diff q)]
    have h2 : dx (fun r => warp (u r) * dy v r) q =
        deriv warp (u q) * dx u q * dy v q + warp (u q) * dx (dy v) q := by
      rw [dx_mul hwu_diff hdyv_diff, dx_comp (contDiff_warp.differentiable (by simp) (u q)) (hu_diff q)]
    have h2' : dx (fun r => warp (u r) * dy v r) q =
        ε * deriv warp q.1 * A q + ε * warp q.1 * dx A q := by
      have hfun : (fun r => warp (u r) * dy v r) = fun r => (ε * warp r.1) * A r := funext hdy_v
      rw [hfun]
      have hw_diff : DifferentiableAt ℝ (fun r : ℝ × ℝ => ε * warp r.1) q :=
        (differentiableAt_const ε).mul
          ((contDiff_warp.differentiable (by simp) q.1).comp q differentiableAt_fst)
      rw [dx_mul hw_diff (hA_diff q)]
      have hdxw : dx (fun r : ℝ × ℝ => ε * warp r.1) q = ε * deriv warp q.1 := by
        rw [dx_mul (F := fun _ => ε) (G := fun r => warp r.1) (differentiableAt_const ε)
          ((contDiff_warp.differentiable (by simp) q.1).comp q differentiableAt_fst),
          dx_const, zero_mul, zero_add, dx_fst_comp (contDiff_warp.differentiable (by simp) q.1)]
      rw [hdxw]
    have hdyB_q := hdyB q
    have hdxA_q := hdxA q
    have hdyu_q := hdy_u q
    have hdyv_q := hdy_v q
    have hAB_q := hAB q
    have hw_ne : warp (u q) ≠ 0 := warp_ne_zero (u q)
    have hB_def : B q = warp (u q) * dx v q := rfl
    have hA_def : A q = dx u q := rfl
    unfold hWarp
    -- Eliminate dy (dx v) q = dx (dy v) q
    have hsub : warp (u q) * (dy B q - dx (fun r => warp (u r) * dy v r) q) =
        warp (u q) * (deriv warp (u q) * dy u q * dx v q - deriv warp (u q) * dx u q * dy v q) := by
      rw [h1, h2, hsym]; ring
    have hsub' : dy B q - dx (fun r => warp (u r) * dy v r) q =
        deriv warp (u q) * dy u q * dx v q - deriv warp (u q) * dx u q * dy v q :=
      mul_left_cancel₀ hw_ne hsub
    rw [hdyB_q, h2', hdxA_q] at hsub'
    have hterm1 : warp (u q) * (deriv warp (u q) * dy u q * dx v q) =
        deriv warp (u q) * (ε * warp q.1 * (B q) ^ 2) := by
      rw [hdyu_q]; nlinarith [hB_def]
    have hterm2 : warp (u q) * (deriv warp (u q) * dx u q * dy v q) =
        deriv warp (u q) * (ε * warp q.1 * (A q) ^ 2) := by
      rw [← hA_def]
      calc warp (u q) * (deriv warp (u q) * A q * dy v q)
          = deriv warp (u q) * A q * (warp (u q) * dy v q) := by ring
        _ = deriv warp (u q) * A q * (ε * warp q.1 * A q) := by rw [hdyv_q]
        _ = deriv warp (u q) * (ε * warp q.1 * (A q) ^ 2) := by ring
    field_simp [hw_ne]
    linear_combination warp (u q) * hsub' + hterm1 - hterm2 -
      deriv warp (u q) * ε * warp q.1 * hAB_q
  -- Explicit formulas for α and β
  have hα_eq : ∀ q, α q = -hWarp (u q) * B q := by
    intro q
    have h1 := htors1 q
    have h2 := htors2 q
    have h3 := hAB q
    have hw_ne : warp q.1 ≠ 0 := warp_ne_zero q.1
    have hprod : ε * warp q.1 * (α q + hWarp (u q) * B q) = 0 := by
      linear_combination -A q * h1 + B q * h2 - ε * warp q.1 * α q * h3
    have hne : ε * warp q.1 ≠ 0 := mul_ne_zero hε_ne hw_ne
    have h0 := (mul_eq_zero.mp hprod).resolve_left hne
    linarith
  have hβ_eq : ∀ q, β q = ε * deriv warp q.1 - ε * warp q.1 * hWarp (u q) * A q := by
    intro q
    have h1 := htors1 q
    have h2 := htors2 q
    have h3 := hAB q
    linear_combination A q * h2 - B q * h1 + (ε * deriv warp q.1 - β q) * h3
  -- Compute dy α p - dx β p = 0 from the definition of α, β
  have hcurv_zero : dy α p - dx β p = 0 := by
    have hdxA_diff : DifferentiableAt ℝ (dx A) p := (contDiff_dx hA_cd).differentiable (by norm_num) p
    have hdyA_diff : DifferentiableAt ℝ (dy A) p := (contDiff_dy hA_cd).differentiable (by norm_num) p
    have hdxB_diff : DifferentiableAt ℝ (dx B) p := (contDiff_dx hB_cd).differentiable (by norm_num) p
    have hdyB_diff : DifferentiableAt ℝ (dy B) p := (contDiff_dy hB_cd).differentiable (by norm_num) p
    have hdyα : dy α p =
        dy A p * dx B p + A p * dy (dx B) p - (dy B p * dx A p + B p * dy (dx A) p) := by
      dsimp [α]
      rw [dy_sub (F := fun q => A q * dx B q) (G := fun q => B q * dx A q)
            ((hA_diff p).mul hdxB_diff) ((hB_diff p).mul hdxA_diff),
          dy_mul (hA_diff p) hdxB_diff, dy_mul (hB_diff p) hdxA_diff]
    have hdxβ : dx β p =
        dx A p * dy B p + A p * dx (dy B) p - (dx B p * dy A p + B p * dx (dy A) p) := by
      dsimp [β]
      rw [dx_sub (F := fun q => A q * dy B q) (G := fun q => B q * dy A q)
            ((hA_diff p).mul hdyB_diff) ((hB_diff p).mul hdyA_diff),
          dx_mul (hA_diff p) hdyB_diff, dx_mul (hB_diff p) hdyA_diff]
    rw [hdyα, hdxβ, dy_dx_eq_dx_dy hA_cd p, dy_dx_eq_dx_dy hB_cd p]
    have h1 := hdxA p
    have h2 := hdxB p
    have h3 := hdyA p
    have h4 := hdyB p
    rw [h1, h2, h3, h4]
    ring
  -- Compute dy α p and dx β p from the explicit formulas
  have hα_fun : α = fun q => (-hWarp (u q)) * B q := by ext q; rw [hα_eq q]
  have hβ_fun : β = fun q => ε * deriv warp q.1 - (ε * warp q.1) * (hWarp (u q) * A q) := by
    ext q; rw [hβ_eq q]; ring
  have hhu_diff : DifferentiableAt ℝ (fun q => hWarp (u q)) p :=
    (contDiff_hWarp.differentiable (by simp) (u p)).comp p (hu_diff p)
  have hdyα_exp : dy α p =
      -deriv hWarp (u p) * dy u p * B p - hWarp (u p) * dy B p := by
    rw [hα_fun, dy_mul (F := fun q => -hWarp (u q)) (G := B) hhu_diff.neg (hB_diff p)]
    have hneg : dy (fun q => -hWarp (u q)) p = -deriv hWarp (u p) * dy u p := by
      have h1 : (fun q => -hWarp (u q)) = fun q => (-1 : ℝ) * hWarp (u q) := by ext q; ring
      rw [h1, dy_mul (differentiableAt_const _) hhu_diff, dy_const, zero_mul, zero_add,
          dy_comp (contDiff_hWarp.differentiable (by simp) (u p)) (hu_diff p)]
      ring
    rw [hneg]; ring
  have hdxβ_exp : dx β p =
      ε * deriv (deriv warp) p.1 -
      ε * deriv warp p.1 * hWarp (u p) * A p -
      ε * warp p.1 * (deriv hWarp (u p) * dx u p * A p + hWarp (u p) * dx A p) := by
    rw [hβ_fun]
    have hdw_cd : ContDiff ℝ ⊤ (deriv warp) := by
      have : deriv warp = fun t => -Real.sin t := funext deriv_warp
      rw [this]; exact Real.contDiff_sin.neg
    have h1_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ => ε * deriv warp q.1) p :=
      (differentiableAt_const ε).mul
        ((hdw_cd.differentiable (by simp) p.1).comp p differentiableAt_fst)
    have h2_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ => ε * warp q.1) p :=
      (differentiableAt_const ε).mul
        ((contDiff_warp.differentiable (by simp) p.1).comp p differentiableAt_fst)
    have h3_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ => hWarp (u q) * A q) p :=
      hhu_diff.mul (hA_diff p)
    have h23_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ => ε * warp q.1 * (hWarp (u q) * A q)) p :=
      h2_diff.mul h3_diff
    rw [dx_sub h1_diff h23_diff, dx_mul h2_diff h3_diff, dx_mul hhu_diff (hA_diff p),
        dx_comp (contDiff_hWarp.differentiable (by simp) (u p)) (hu_diff p)]
    have hdx1 : dx (fun q : ℝ × ℝ => ε * deriv warp q.1) p = ε * deriv (deriv warp) p.1 := by
      rw [dx_mul (F := fun _ => ε) (G := fun q => deriv warp q.1) (differentiableAt_const ε)
        ((hdw_cd.differentiable (by simp) p.1).comp p differentiableAt_fst),
        dx_const, zero_mul, zero_add, dx_fst_comp (hdw_cd.differentiable (by simp) p.1)]
    have hdx2 : dx (fun q : ℝ × ℝ => ε * warp q.1) p = ε * deriv warp p.1 := by
      rw [dx_mul (F := fun _ => ε) (G := fun q => warp q.1) (differentiableAt_const ε)
        ((contDiff_warp.differentiable (by simp) p.1).comp p differentiableAt_fst),
        dx_const, zero_mul, zero_add, dx_fst_comp (contDiff_warp.differentiable (by simp) p.1)]
    rw [hdx1, hdx2]
    ring
  -- Combine everything
  rw [hdyα_exp, hdxβ_exp, hdy_u p, hdyB p, hβ_eq p, hdxA p, hα_eq p,
      deriv_hWarp (u p), deriv_deriv_warp (u p), deriv_deriv_warp p.1] at hcurv_zero
  have hAB_p := hAB p
  have hA_def : A p = dx u p := rfl
  have hw_p : warp p.1 ≠ 0 := warp_ne_zero p.1
  have hfinal : ε * warp p.1 * (Real.cos (u p) / warp (u p) - Real.cos p.1 / warp p.1) = 0 := by
    rw [← hA_def] at hcurv_zero
    have hB2 : B p ^ 2 = A p ^ 2 - 1 := by linarith
    field_simp [hw_p, warp_ne_zero (u p)] at hcurv_zero ⊢
    rw [hB2] at hcurv_zero
    linarith
  have h0 := (mul_eq_zero.mp hfinal).resolve_left (mul_ne_zero hε_ne hw_p)
  linarith

lemma cos_origin_eq_one (φ : LorentzIsometry) : Real.cos (φ.toFun (0, 0)).1 = 1 := by
  have h := isometry_preserves_curvature φ (0, 0)
  have h0 : warp 0 = 3 := by unfold warp; norm_num
  have hcos0 : Real.cos 0 = 1 := Real.cos_zero
  rw [hcos0, h0] at h
  have hw : warp (φ.toFun (0, 0)).1 = 2 + Real.cos (φ.toFun (0, 0)).1 := rfl
  have hpos := warp_pos (φ.toFun (0, 0)).1
  rw [hw] at h hpos
  have h1 : 3 * Real.cos (φ.toFun (0, 0)).1 = 2 + Real.cos (φ.toFun (0, 0)).1 := by
    field_simp [ne_of_gt hpos] at h
    linarith
  linarith

noncomputable def transIso (k : ℤ) : LorentzIsometry where
  toFun := fun p => (p.1 + 2 * Real.pi * k, p.2)
  invFun := fun p => (p.1 - 2 * Real.pi * k, p.2)
  left_inv := fun p => by ext <;> simp
  right_inv := fun p => by ext <;> simp
  contDiff_toFun := (contDiff_fst.add contDiff_const).prodMk contDiff_snd
  contDiff_invFun := (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  preserves_metric := by
    intro p w₁ w₂
    have hfderiv : fderiv ℝ (fun q : ℝ × ℝ => (q.1 + 2 * Real.pi * k, q.2)) p =
        ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => (q.1 + 2 * Real.pi * k, q.2))
          (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := by
        have hadd : (fun q : ℝ × ℝ => (q.1 + 2 * Real.pi * k, q.2)) =
            fun q => q + (2 * Real.pi * k, 0) := by
          ext q <;> simp
        rw [hadd]
        exact (hasFDerivAt_id p).add_const (2 * Real.pi * k, 0)
      exact h1.fderiv
    rw [hfderiv]
    simp only [ContinuousLinearMap.id_apply, lorentzMetric, warp]
    have hcos : Real.cos (p.1 + 2 * Real.pi * k) = Real.cos p.1 := by
      have : p.1 + 2 * Real.pi * k = p.1 + (k : ℤ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_add_int_mul_two_pi]
    rw [hcos]

lemma continuous_eval_fst : Continuous (fun φ : LorentzIsometry => (φ.toFun (0, 0)).1) := by
  have h1 : Continuous (fun φ : LorentzIsometry =>
      (⟨φ.toFun, φ.contDiff_toFun.continuous⟩ : C(ℝ × ℝ, ℝ × ℝ))) :=
    continuous_induced_dom
  have h2 : Continuous (fun f : C(ℝ × ℝ, ℝ × ℝ) => f (0, 0)) :=
    continuous_eval_const (0, 0)
  exact continuous_fst.comp (h2.comp h1)

lemma transIso_components_injective :
    Function.Injective (fun k : ℤ => ConnectedComponents.mk (transIso k)) := by
  intro k l hkl
  by_contra hne
  have hmem : transIso l ∈ connectedComponent (transIso k) := by
    have hceq : connectedComponent (transIso k) = connectedComponent (transIso l) :=
      ConnectedComponents.coe_eq_coe.mp hkl
    rw [hceq]
    exact mem_connectedComponent
  have hconn : IsPreconnected (connectedComponent (transIso k)) :=
    isPreconnected_connectedComponent
  let ev : LorentzIsometry → ℝ := fun φ => (φ.toFun (0, 0)).1
  have himg : IsPreconnected (ev '' connectedComponent (transIso k)) :=
    hconn.image ev continuous_eval_fst.continuousOn
  have hk_mem : (2 * Real.pi * k : ℝ) ∈ ev '' connectedComponent (transIso k) :=
    ⟨transIso k, mem_connectedComponent, by simp [ev, transIso]⟩
  have hl_mem : (2 * Real.pi * l : ℝ) ∈ ev '' connectedComponent (transIso k) :=
    ⟨transIso l, hmem, by simp [ev, transIso]⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hkl_le : (k : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    have hmid : (2 * Real.pi * k + Real.pi : ℝ) ∈ ev '' connectedComponent (transIso k) :=
      himg.Icc_subset hk_mem hl_mem ⟨by linarith, by nlinarith⟩
    rcases hmid with ⟨φ, _, hφ⟩
    have hcos1 := cos_origin_eq_one φ
    rw [show (φ.toFun (0, 0)).1 = 2 * Real.pi * k + Real.pi from hφ] at hcos1
    have hcos_neg : Real.cos (2 * Real.pi * k + Real.pi) = -1 := by
      have : 2 * Real.pi * k + Real.pi = Real.pi + (k : ℤ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_add_int_mul_two_pi, Real.cos_pi]
    linarith
  · have hlk_le : (l : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    have hmid : (2 * Real.pi * l + Real.pi : ℝ) ∈ ev '' connectedComponent (transIso k) :=
      himg.Icc_subset hl_mem hk_mem ⟨by linarith, by nlinarith⟩
    rcases hmid with ⟨φ, _, hφ⟩
    have hcos1 := cos_origin_eq_one φ
    rw [show (φ.toFun (0, 0)).1 = 2 * Real.pi * l + Real.pi from hφ] at hcos1
    have hcos_neg : Real.cos (2 * Real.pi * l + Real.pi) = -1 := by
      have : 2 * Real.pi * l + Real.pi = Real.pi + (l : ℤ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_add_int_mul_two_pi, Real.cos_pi]
    linarith

end OMA_mo_203402_Proof

theorem OMA.solution : type_of% @OMA.S_mo_203402.main :=
  Infinite.of_injective _ OMA_mo_203402_Proof.transIso_components_injective
