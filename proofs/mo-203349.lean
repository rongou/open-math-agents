import OMAStatements.S_mo_203349

private lemma deriv_fst_eq_fderiv {f : ℝ × ℝ → ℝ} (hf : Differentiable ℝ f) (t s : ℝ) :
    deriv (fun u : ℝ => f (u, s)) t = fderiv ℝ f (t, s) (1, 0) := by
  have h1 : HasDerivAt (fun u : ℝ => (u, s)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
  exact ((hf (t, s)).hasFDerivAt.comp_hasDerivAt t h1).deriv

private lemma deriv_snd_fderiv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t s : ℝ) :
    deriv (fun v : ℝ => fderiv ℝ f (t, v) (1, 0)) s =
      fderiv ℝ (fun p : ℝ × ℝ => fderiv ℝ f p (1, 0)) (t, s) (0, 1) := by
  have hF : Differentiable ℝ (fun p : ℝ × ℝ => fderiv ℝ f p (1, 0)) := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
    exact (h1.clm_apply contDiff_const).differentiable (by norm_num)
  have h2 : HasDerivAt (fun v : ℝ => (t, v)) (0, 1) s :=
    (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
  exact ((hF (t, s)).hasFDerivAt.comp_hasDerivAt s h2).deriv

theorem OMA.solution : type_of% @OMA.S_mo_203349.main := by
  intro E _ _ κ hκ x v hf
  set f : ℝ × ℝ → ℝ := fun p => κ (x + p.1 • v) (x + p.2 • v)
  have hf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hF_cont : ContDiff ℝ 1 (fun p : ℝ × ℝ => fderiv ℝ f p (1, 0)) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hF_diff : Differentiable ℝ (fun p : ℝ × ℝ => fderiv ℝ f p (1, 0)) :=
    hF_cont.differentiable (by norm_num)
  set G : ℝ × ℝ → ℝ := fun p => fderiv ℝ (fun q : ℝ × ℝ => fderiv ℝ f q (1, 0)) p (0, 1)
  have hG_cont : Continuous G :=
    (hF_cont.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hG0 : G (0, 0) = OMA.S_mo_203349.alphaDiag κ x v := by
    unfold OMA.S_mo_203349.alphaDiag
    have hfun : (fun s : ℝ => deriv (fun t : ℝ => f (t, s)) 0) =
        (fun s : ℝ => fderiv ℝ f (0, s) (1, 0)) := by
      ext s
      exact deriv_fst_eq_fderiv hf_diff 0 s
    change G (0, 0) = deriv (fun s : ℝ => deriv (fun t : ℝ => f (t, s)) 0) 0
    rw [hfun, deriv_snd_fderiv hf 0 0]
  rw [← hG0]
  have hnonneg : ∀ h : ℝ, 0 < h →
      0 ≤ (f (h, h) - f (h, 0) - f (0, h) + f (0, 0)) / h ^ 2 := by
    intro h hh
    have hpsd := hκ.psd 2 ![x + h • v, x] ![1 / h, -1 / h]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hpsd
    have hEq :
        (f (h, h) - f (h, 0) - f (0, h) + f (0, 0)) / h ^ 2 =
        1 / h * (1 / h) * κ (x + h • v) (x + h • v) +
        1 / h * (-1 / h) * κ (x + h • v) x +
        (-1 / h * (1 / h) * κ x (x + h • v) +
        -1 / h * (-1 / h) * κ x x) := by
      simp only [f, zero_smul, add_zero]
      ring
    linarith
  have hmem : ∀ h : ℝ, 0 < h →
      ∃ p : ℝ × ℝ, p.1 ∈ Set.Ioo 0 h ∧ p.2 ∈ Set.Ioo 0 h ∧
        G p = (f (h, h) - f (h, 0) - f (0, h) + f (0, 0)) / h ^ 2 := by
    intro h hh
    set g : ℝ → ℝ := fun t => f (t, h) - f (t, 0)
    have hg_diff : Differentiable ℝ g := by
      have h1 : Differentiable ℝ (fun t : ℝ => f (t, h)) :=
        hf_diff.comp (differentiable_id.prodMk (differentiable_const h))
      have h2 : Differentiable ℝ (fun t : ℝ => f (t, 0)) :=
        hf_diff.comp (differentiable_id.prodMk (differentiable_const 0))
      exact h1.sub h2
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope g hh
      hg_diff.continuous.continuousOn (fun t _ => hg_diff.differentiableAt.differentiableWithinAt)
    have hg_deriv : deriv g ξ = fderiv ℝ f (ξ, h) (1, 0) - fderiv ℝ f (ξ, 0) (1, 0) := by
      have h1 : HasDerivAt (fun t : ℝ => f (t, h)) (fderiv ℝ f (ξ, h) (1, 0)) ξ := by
        rw [← deriv_fst_eq_fderiv hf_diff ξ h]
        exact (hf_diff.comp (differentiable_id.prodMk (differentiable_const h))).differentiableAt.hasDerivAt
      have h2 : HasDerivAt (fun t : ℝ => f (t, 0)) (fderiv ℝ f (ξ, 0) (1, 0)) ξ := by
        rw [← deriv_fst_eq_fderiv hf_diff ξ 0]
        exact (hf_diff.comp (differentiable_id.prodMk (differentiable_const 0))).differentiableAt.hasDerivAt
      exact (h1.sub h2).deriv
    set k : ℝ → ℝ := fun s => fderiv ℝ f (ξ, s) (1, 0)
    have hk_diff : Differentiable ℝ k :=
      hF_diff.comp ((differentiable_const ξ).prodMk differentiable_id)
    obtain ⟨η, hη, hη_eq⟩ := exists_deriv_eq_slope k hh
      hk_diff.continuous.continuousOn (fun s _ => hk_diff.differentiableAt.differentiableWithinAt)
    refine ⟨(ξ, η), hξ, hη, ?_⟩
    have hk_deriv : deriv k η = G (ξ, η) := deriv_snd_fderiv hf ξ η
    rw [← hk_deriv, hη_eq]
    have hkh : k h - k 0 = deriv g ξ := hg_deriv.symm
    rw [hkh, hξ_eq]
    simp only [g, sub_zero]
    field_simp [hh.ne']
    ring
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {p : ℝ × ℝ | G p < 0} := isOpen_lt hG_cont continuous_const
  have hmem0 : (0, 0) ∈ {p : ℝ × ℝ | G p < 0} := hlt
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨ε, hε, hball⟩ := hopen (0, 0) hmem0
  obtain ⟨p, hp1, hp2, hpG⟩ := hmem (ε / 2) (by linarith)
  have hp_in : p ∈ Metric.ball (0, 0) ε := by
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [Real.dist_eq, sub_zero, abs_of_pos hp1.1, abs_of_pos hp2.1]
    exact max_lt (by linarith [hp1.2]) (by linarith [hp2.2])
  have hGp_neg : G p < 0 := hball hp_in
  have hGp_nonneg : 0 ≤ G p := by
    rw [hpG]
    exact hnonneg (ε / 2) (by linarith)
  linarith
