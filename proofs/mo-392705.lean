import OMAStatements.S_mo_392705

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma fderiv_eq_const_of_inner_const
    (σ : ℝ) (hσ : 0 < σ) (f : E2 → E2)
    (hf : ContDiffOn ℝ 2 f (Metric.ball 0 1))
    (hiso : ∀ x ∈ Metric.ball (0 : E2) 1, ∀ u v : E2,
      inner ℝ (fderiv ℝ f x u) (fderiv ℝ f x v) = σ ^ 2 * inner ℝ u v) :
    ∀ x ∈ Metric.ball (0 : E2) 1, fderiv ℝ f x = fderiv ℝ f 0 := by
  have hopen : IsOpen (Metric.ball (0 : E2) 1) := Metric.isOpen_ball
  have hconv : Convex ℝ (Metric.ball (0 : E2) 1) := convex_ball 0 1
  have hdiff_df : DifferentiableOn ℝ (fderiv ℝ f) (Metric.ball (0 : E2) 1) := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) (Metric.ball (0 : E2) 1) := by
      have h2 := hf.fderivWithin hopen.uniqueDiffOn (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
      refine h2.congr (fun x hx => ?_)
      exact (fderivWithin_of_isOpen hopen hx).symm
    exact h1.differentiableOn one_ne_zero
  have hzero : ∀ x ∈ Metric.ball (0 : E2) 1, fderiv ℝ (fderiv ℝ f) x = 0 := by
    intro x hx
    have hf_at : ContDiffAt ℝ 2 f x := hf.contDiffAt (hopen.mem_nhds hx)
    have hdf_at : DifferentiableAt ℝ (fderiv ℝ f) x := hdiff_df.differentiableAt (hopen.mem_nhds hx)
    have hsymm : ∀ u v : E2, fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fderiv ℝ f) x v u := by
      intro u v
      exact hf_at.isSymmSndFDerivAt (by norm_num) u v
    have hanti : ∀ u v w : E2,
        inner ℝ (fderiv ℝ (fderiv ℝ f) x u v) (fderiv ℝ f x w) +
        inner ℝ (fderiv ℝ f x v) (fderiv ℝ (fderiv ℝ f) x u w) = 0 := by
      intro u v w
      have hconst : ∀ y ∈ Metric.ball (0 : E2) 1,
          inner ℝ (fderiv ℝ f y v) (fderiv ℝ f y w) = σ ^ 2 * inner ℝ v w :=
        fun y hy => hiso y hy v w
      have hhas1 : HasFDerivAt (fun y => fderiv ℝ f y v)
          ((ContinuousLinearMap.apply ℝ E2 v).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
        (ContinuousLinearMap.apply ℝ E2 v).hasFDerivAt.comp x hdf_at.hasFDerivAt
      have hhas2 : HasFDerivAt (fun y => fderiv ℝ f y w)
          ((ContinuousLinearMap.apply ℝ E2 w).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
        (ContinuousLinearMap.apply ℝ E2 w).hasFDerivAt.comp x hdf_at.hasFDerivAt
      have hhas_inner := hhas1.inner ℝ hhas2
      have hhas_zero : HasFDerivAt (fun y => inner ℝ (fderiv ℝ f y v) (fderiv ℝ f y w)) (0 : E2 →L[ℝ] ℝ) x := by
        have h0 : HasFDerivAt (fun _ : E2 => σ ^ 2 * inner ℝ v w) (0 : E2 →L[ℝ] ℝ) x :=
          hasFDerivAt_const (𝕜 := ℝ) (σ ^ 2 * inner ℝ v w) x
        exact h0.congr_of_eventuallyEq (Filter.eventually_of_mem (hopen.mem_nhds hx) hconst)
      have heq := hhas_inner.unique hhas_zero
      have := congr_arg (fun L => L u) heq
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.apply_apply, fderivInnerCLM_apply, ContinuousLinearMap.zero_apply] at this
      linarith
    have hA0 : ∀ u v w : E2, inner ℝ (fderiv ℝ (fderiv ℝ f) x u v) (fderiv ℝ f x w) = 0 := by
      intro u v w
      have h1 := hanti u v w
      have h2 := hanti v w u
      have h3 := hanti w u v
      rw [real_inner_comm _ (fderiv ℝ f x v)] at h1
      rw [real_inner_comm _ (fderiv ℝ f x w)] at h2
      rw [real_inner_comm _ (fderiv ℝ f x u)] at h3
      rw [hsymm v u] at h2
      rw [hsymm w v] at h3
      rw [hsymm w u] at h3
      linarith
    have hsurj : Function.Surjective (fderiv ℝ f x) := by
      have hinj : Function.Injective (fderiv ℝ f x) := by
        intro a b hab
        have hsub : fderiv ℝ f x (a - b) = 0 := by
          rw [map_sub, hab, sub_self]
        have hnorm := hiso x hx (a - b) (a - b)
        rw [hsub, inner_zero_left] at hnorm
        have hinner0 : inner ℝ (a - b) (a - b) = 0 := by
          have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
          nlinarith
        exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner0)
      exact LinearMap.injective_iff_surjective.mp hinj
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.zero_apply]
    obtain ⟨w, hw⟩ := hsurj (fderiv ℝ (fderiv ℝ f) x u v)
    have h := hA0 u v w
    rw [hw] at h
    exact inner_self_eq_zero.mp h
  intro x hx
  have h0mem : (0 : E2) ∈ Metric.ball (0 : E2) 1 := Metric.mem_ball_self zero_lt_one
  exact hconv.is_const_of_fderivWithin_eq_zero hdiff_df
    (fun y hy => by rw [fderivWithin_of_isOpen hopen hy]; exact hzero y hy) hx h0mem

theorem OMA.solution : type_of% @OMA.S_mo_392705.main := by
  intro σ hσ E
  constructor
  · rintro ⟨f, hf, hiso, rfl⟩
    refine ⟨f 0, ?_⟩
    have hopen : IsOpen (Metric.ball (0 : E2) 1) := Metric.isOpen_ball
    have hconv : Convex ℝ (Metric.ball (0 : E2) 1) := convex_ball 0 1
    have h0mem : (0 : E2) ∈ Metric.ball (0 : E2) 1 := Metric.mem_ball_self zero_lt_one
    have hconst_df := fderiv_eq_const_of_inner_const σ hσ f hf hiso
    let L : E2 →L[ℝ] E2 := fderiv ℝ f 0
    have hf_eq : ∀ x ∈ Metric.ball (0 : E2) 1, f x = f 0 + L x := by
      intro x hx
      have hg_diff : DifferentiableOn ℝ (fun y => f y - L y) (Metric.ball 0 1) :=
        (hf.differentiableOn (by norm_num)).sub L.differentiable.differentiableOn
      have hg_zero : ∀ y ∈ Metric.ball (0 : E2) 1,
          fderivWithin ℝ (fun z => f z - L z) (Metric.ball 0 1) y = 0 := by
        intro y hy
        rw [fderivWithin_of_isOpen hopen hy]
        have hf_at : DifferentiableAt ℝ f y :=
          (hf.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hy)
        rw [fderiv_fun_sub hf_at L.differentiableAt, L.fderiv, hconst_df y hy, sub_self]
      have h := hconv.is_const_of_fderivWithin_eq_zero hg_diff hg_zero hx h0mem
      simp only [map_zero, sub_zero] at h
      rw [eq_add_of_sub_eq h, add_comm]
    have hL_norm : ∀ u : E2, ‖L u‖ = σ * ‖u‖ := by
      intro u
      have h1 := hiso 0 h0mem u u
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
      have h2 : ‖L u‖ ^ 2 = (σ * ‖u‖) ^ 2 := by
        rw [mul_pow]
        exact h1
      nlinarith [norm_nonneg (L u), norm_nonneg u, mul_nonneg hσ.le (norm_nonneg u)]
    have hL_surj : Function.Surjective L := by
      have hinj : Function.Injective L := by
        intro a b hab
        have hsub : L (a - b) = 0 := by rw [map_sub, hab, sub_self]
        have hn := hL_norm (a - b)
        rw [hsub, norm_zero] at hn
        have : ‖a - b‖ = 0 := by nlinarith
        exact sub_eq_zero.mp (norm_eq_zero.mp this)
      exact LinearMap.injective_iff_surjective.mp hinj
    ext y
    simp only [Set.mem_image, Metric.mem_ball, dist_eq_norm]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hf_eq x hx, add_sub_cancel_left, hL_norm x]
      rw [sub_zero] at hx
      nlinarith
    · intro hy
      obtain ⟨x, hx⟩ := hL_surj (y - f 0)
      have hx_norm : ‖x‖ < 1 := by
        have hn := hL_norm x
        rw [hx] at hn
        nlinarith
      have hx_mem : x ∈ Metric.ball (0 : E2) 1 := by
        simp only [Metric.mem_ball, dist_eq_norm, sub_zero]
        exact hx_norm
      refine ⟨x, hx_mem, ?_⟩
      rw [hf_eq x hx_mem, hx, add_sub_cancel]
  · rintro ⟨c, rfl⟩
    let f : E2 → E2 := fun x => σ • x + c
    refine ⟨f, ?_, ?_, ?_⟩
    · exact (((contDiff_const (c := σ)).smul contDiff_id).add (contDiff_const (c := c))).contDiffOn
    · intro x _ u v
      have hdf : fderiv ℝ f x = σ • ContinuousLinearMap.id ℝ E2 := by
        have h1 : HasFDerivAt f (σ • ContinuousLinearMap.id ℝ E2) x :=
          ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul σ).add_const c
        exact h1.fderiv
      rw [hdf]
      simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.id_apply,
        inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    · ext y
      simp only [Set.mem_image, Metric.mem_ball, dist_eq_norm, f]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [sub_zero] at hx
        rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hσ.le]
        nlinarith
      · intro hy
        refine ⟨σ⁻¹ • (y - c), ?_, ?_⟩
        · rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)]
          rw [inv_mul_lt_iff₀ hσ]
          linarith
        · rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul, sub_add_cancel]
