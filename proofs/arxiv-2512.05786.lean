import OMAStatements.S_arxiv_2512_05786

open OMA.S_arxiv_2512_05786 Complex

private noncomputable def p (z : ℂ) := z * (z*z+1)
private noncomputable def q (z : ℂ) := I * (z*z+1) - (ofRealCLM.comp imCLM) z
private noncomputable def X (z : ℂ) := p z * q z

private lemma dp (z v : ℂ) :
    fderiv ℝ p z v = (3*z*z+1)*v := by
  have h : HasDerivAt p (3*z*z+1) z := by
    unfold p
    convert (hasDerivAt_id' z).mul (((hasDerivAt_id' z).mul (hasDerivAt_id' z)).add_const 1) using 1 <;> try rfl
    all_goals simp only [Pi.mul_apply, id_eq] <;> ring
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [mul_comm]

private lemma aq (z : ℂ) : AnalyticAt ℝ q z := by
  unfold q
  exact (by fun_prop : AnalyticAt ℝ (fun w : ℂ => I * (w*w+1)) z).sub
    ((ofRealCLM.comp imCLM).analyticAt z)

private lemma axx (z : ℂ) : AnalyticAt ℝ X z := by
  unfold X
  exact (by unfold p; fun_prop : AnalyticAt ℝ p z).mul (aq z)

private lemma dX (z v : ℂ) (hp : p z = 0) :
    fderiv ℝ X z v = q z * ((3*z*z+1)*v) := by
  unfold X
  rw [fderiv_fun_mul (by unfold p; fun_prop) (aq z).differentiableAt]
  simp [hp, dp, smul_eq_mul]

private lemma dXzero (v : ℂ) : fderiv ℝ X 0 v = I*v := by
  rw [dX 0 v (by simp [p])]
  simp [q]

private lemma dXi (v : ℂ) : fderiv ℝ X I v = v + v := by
  rw [dX I v (by simp [p, I_mul_I])]
  simp [q, I_mul_I, mul_assoc]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2512_05786.main) := by
  intro h
  have hb : Function.Bijective (fderiv ℝ X 0) := by
    have he : (fun v => fderiv ℝ X 0 v) = fun v => I*v := funext dXzero
    change Function.Bijective (fun v => fderiv ℝ X 0 v)
    rw [he]
    exact (Equiv.mulLeft₀ I I_ne_zero).bijective
  have hr : ∀ z : ℂ, X (star z) = -star (X z) := by
    intro z
    unfold X p q
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, Complex.star_def] <;> ring
  obtain ⟨V, h, H, hv, hj, ha, hd, hH, hh⟩ :=
    h Set.univ X isOpen_univ (by simp) (by simp) (fun z _ => axx z)
      (by simp [X, p]) hb (fun z _ => hr z)
  have hi : X I = 0 := by simp [X,p,I_mul_I]
  have ah : AnalyticAt ℝ h I := ha I (by simp)
  have aH : AnalyticAt ℝ H (h I) := hH _ (hj.mapsTo (by simp))
  let D := fderiv ℝ h I
  let B := fderiv ℝ (fderiv ℝ H) (h I)
  have sym : B 1 I = B I 1 :=
    aH.contDiffAt.isSymmSndFDerivAt_of_omega 1 I
  let Y := fun z => fderiv ℝ h z (X z)
  have dy : HasFDerivAt Y (D.comp (fderiv ℝ X I)) I := by
    have t := ah.fderiv.differentiableAt.hasFDerivAt.clm_apply
      (axx I).differentiableAt.hasFDerivAt
    simpa [Y, D, hi] using t
  have dh : HasFDerivAt h D I := ah.differentiableAt.hasFDerivAt
  have db : HasFDerivAt (fun z => fderiv ℝ H (h z)) (B.comp D) I :=
    aH.fderiv.differentiableAt.hasFDerivAt.comp I dh
  have dr := reCLM.hasFDerivAt.comp I dy
  have di := imCLM.hasFDerivAt.comp I dy
  have d1 := db.clm_apply (hasFDerivAt_const (1 : ℂ) I)
  have d2 := db.clm_apply (hasFDerivAt_const I (Complex.I : ℂ))
  have er : (fun z => (Y z).re) = fun z => fderiv ℝ H (h z) I :=
    funext fun z => (hh z (by simp)).1
  have ei : (fun z => (Y z).im) = fun z => -(fderiv ℝ H (h z) 1) :=
    funext fun z => (hh z (by simp)).2
  obtain ⟨u, hu⟩ := (hd I (by simp)).2 (1 : ℂ)
  obtain ⟨v, hv'⟩ := (hd I (by simp)).2 I
  change D u = 1 at hu
  change D v = I at hv'
  have e1 := congrArg (fun f : ℂ → ℝ => fderiv ℝ f I u) er
  have e2 := congrArg (fun f : ℂ → ℝ => fderiv ℝ f I v) ei
  change fderiv ℝ ((reCLM : ℂ → ℝ) ∘ Y) I u = _ at e1
  change fderiv ℝ ((imCLM : ℂ → ℝ) ∘ Y) I v = fderiv ℝ (-(fun z => fderiv ℝ H (h z) 1)) I v at e2
  rw [dr.fderiv, d2.fderiv] at e1
  rw [di.fderiv, d1.neg.fderiv] at e2
  simp [dXi, hu, hv', two_nsmul] at e1 e2
  linarith
