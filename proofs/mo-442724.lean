import OMAStatements.S_mo_442724

open Set Complex Filter
open scoped ContDiff Topology

private noncomputable def u (z : ℂ) : ℝ :=
  (1/4 : ℝ) * (1 + (reCLM z ^ 2 - 1)^2 + (40 - 6 * reCLM z ^ 2) * imCLM z ^ 2 + imCLM z ^ 4)

private lemma du (z w : ℂ) : fderiv ℝ u z w =
    (z.re^3-z.re-3*z.re*z.im^2)*w.re +
    (20*z.im-3*z.re^2*z.im+z.im^3)*w.im := by
  unfold u
  simp (disch := fun_prop) only [fderiv_fun_mul, fderiv_fun_add, fderiv_fun_sub,
    fderiv_fun_pow, ContinuousLinearMap.fderiv, fderiv_const_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul, ContinuousLinearMap.zero_apply]
  simp only [reCLM_apply, imCLM_apply]
  ring

private lemma hu : ContDiff ℝ ∞ u := by unfold u; fun_prop

private lemma dl (z : ℂ) : Laplacian.laplacian u z = 19 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hd : Differentiable ℝ (fderiv ℝ u) := (contDiff_infty_iff_fderiv.mp hu).2.differentiable (by simp)
  have he (w : ℂ) : fderiv ℝ (fun x => fderiv ℝ u x w) z =
      (fderiv ℝ (fderiv ℝ u) z).flip w := by
    rw [fderiv_clm_apply (hd z) (differentiableAt_const w)]
    simp
  have h1 : (fun x => fderiv ℝ u x (1:ℂ)) = fun x =>
      reCLM x^3-reCLM x-3*reCLM x*imCLM x^2 := by ext x; simp [du]
  have h2 : (fun x => fderiv ℝ u x I) = fun x =>
      20*imCLM x-3*reCLM x^2*imCLM x+imCLM x^3 := by ext x; simp [du]
  rw [← ContinuousLinearMap.flip_apply, ← he, ← ContinuousLinearMap.flip_apply, ← he, h1, h2]
  simp (disch := fun_prop) only [fderiv_fun_mul, fderiv_fun_add, fderiv_fun_sub,
    fderiv_fun_pow, ContinuousLinearMap.fderiv, fderiv_const_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul, ContinuousLinearMap.zero_apply]
  simp only [reCLM_apply, imCLM_apply, one_re, one_im, I_re, I_im]
  ring

private lemma val (z : ℂ) : u z =
    (1 + (z.re ^ 2 - 1)^2 + (40 - 6*z.re^2)*z.im^2 + z.im^4)/4 := by
  simp [u]; ring

private lemma lower (z : ℂ) (h : z.re^2 ≤ 4) :
    (1+(z.re^2-1)^2)/4 ≤ u z := by
  rw [val]
  have h1 := mul_nonneg (show 0 ≤ 40-6*z.re^2 by linarith) (sq_nonneg z.im)
  have h2 : 0 ≤ z.im^4 := by positivity
  linarith

private lemma crit (z : ℂ) (h : z.re^2 ≤ 4) (hd : fderiv ℝ u z = 0) :
    z.im = 0 ∧ (z.re = 0 ∨ z.re^2 = 1) := by
  have hy := congrArg (fun L : ℂ →L[ℝ] ℝ => L I) hd
  simp [du] at hy
  have hy' : z.im*(20-3*z.re^2+z.im^2)=0 := by linear_combination hy
  have hz : z.im = 0 := (mul_eq_zero.mp hy').resolve_right (by nlinarith [sq_nonneg z.im])
  have hx := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) hd
  simp [du, hz] at hx
  refine ⟨hz, ?_⟩
  have hx' : z.re*(z.re^2-1)=0 := by linear_combination hx
  rcases mul_eq_zero.mp hx' with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_442724.main := by
  let V : Set ℂ := {z | z.re^2 < 4}
  let M : Set ℂ := {z | z.re^2 ≤ 4 ∧ u z ≤ 1}
  let S : Set ℂ := V ∩ {z | u z < 1}
  have hV : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  have hS : IsOpen S := hV.inter (isOpen_lt hu.continuous continuous_const)
  have hM : IsClosed M := by
    change IsClosed ({z : ℂ | z.re^2 ≤ 4} ∩ {z | u z ≤ 1})
    exact (isClosed_le (by fun_prop) continuous_const).inter (isClosed_le hu.continuous continuous_const)
  have hMV : M ⊆ V := by
    intro z hz
    rcases (show z.re^2 ≤ 4 ∧ u z ≤ 1 from hz) with ⟨hx, hy⟩
    have hl := lower z hx
    change z.re^2 < 4
    by_contra! hn
    have he : z.re^2 = 4 := le_antisymm hx hn
    rw [he] at hl
    linarith
  have hEq : M = V ∩ {z | u z ≤ 1} := by
    ext z; exact ⟨fun h => ⟨hMV h,h.2⟩, fun h => ⟨le_of_lt h.1,h.2⟩⟩
  have hreg (z : ℂ) (hz : z ∈ M) (he : u z = 1) : fderiv ℝ u z ≠ 0 := by
    intro hd
    rcases crit z hz.1 hd with ⟨hy,hx|hx⟩ <;> norm_num [val, hy, hx] at he
  have hi : interior M = S := by
    apply le_antisymm
    · intro z hz
      have hm := interior_subset hz
      refine ⟨hMV hm, lt_of_le_of_ne hm.2 ?_⟩
      intro he
      apply hreg z hm he
      apply IsLocalMax.fderiv_eq_zero
      filter_upwards [isOpen_interior.mem_nhds hz] with w hw
      exact (interior_subset hw : w ∈ M).2.trans_eq he.symm
    · apply interior_maximal _ hS
      exact fun z hz => ⟨le_of_lt hz.1, le_of_lt hz.2⟩
  have hc : closure S = M := by
    apply le_antisymm
    · rw [← hi]; exact closure_minimal interior_subset hM
    · intro z hz
      by_contra hn
      have he : u z = 1 := by
        by_contra! h
        exact hn (subset_closure ⟨hMV hz, lt_of_le_of_ne hz.2 h⟩)
      apply hreg z hz he
      apply IsLocalMin.fderiv_eq_zero
      filter_upwards [hV.mem_nhds (hMV hz), isClosed_closure.isOpen_compl.mem_nhds hn] with w hw hw'
      rw [he]
      by_contra! h
      exact hw' (subset_closure (show w ∈ S from ⟨hw,h⟩))
  have hp : (1:ℂ) ∈ M := by norm_num [M,val]
  have h0 : (0:ℂ) ∈ S := by norm_num [S,V,val]
  have hpath : IsPathConnected S := by
    refine ⟨0,h0, ?_⟩
    intro z hz
    have hx : z.re^2 < 4 := hz.1
    have hl := lower z hx.le
    have hzu : u z < 1 := hz.2
    have hh : (z.re^2-1)^2 < 3 := by linarith
    have hline : JoinedIn S 0 (z.re : ℂ) := by
      apply JoinedIn.ofLine (f := fun t : ℝ => ((t*z.re : ℝ) : ℂ))
      · fun_prop
      · simp
      · simp
      · rintro _ ⟨t,ht,rfl⟩
        have hts : t^2 ≤ 1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
        have htx : (t*z.re)^2 ≤ z.re^2 := by
          rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) hts
        have hv : (t*z.re)^2-1 < 2 := by nlinarith [sq_nonneg (z.re^2-1)]
        have hb : ((t*z.re)^2-1)^2 < 3 := by
          by_cases he : (t*z.re)^2 ≤ 1
          · nlinarith [sq_nonneg (t*z.re), mul_nonneg (sq_nonneg (t*z.re)) (sub_nonneg.mpr he)]
          · exact lt_of_le_of_lt (sq_le_sq₀ (by linarith) (by linarith) |>.mpr (by linarith)) hh
        change _ ∈ V ∧ _
        simp only [V,mem_setOf_eq,ofReal_re,val,ofReal_im,zero_pow, mul_zero,add_zero]
        exact ⟨by linarith, by linarith⟩
    apply hline.trans
    apply JoinedIn.ofLine (f := fun t : ℝ => (z.re : ℂ) + (↑(t*z.im) : ℂ)*I)
    · fun_prop
    · simp
    · simpa using re_add_im z
    · rintro _ ⟨t,ht,rfl⟩
      have ht2 : t^2 ≤ 1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
      have hy : (t*z.im)^2 ≤ z.im^2 := by rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) ht2
      have hy4 : (t*z.im)^4 ≤ z.im^4 := by
        simpa only [← pow_mul] using (sq_le_sq₀ (sq_nonneg (t*z.im)) (sq_nonneg z.im)).mpr hy
      have hm := mul_le_mul_of_nonneg_left hy (show 0 ≤ 40-6*z.re^2 by linarith)
      change _ ∈ V ∧ _
      simp [V,val,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
      exact ⟨hx, by linarith [show u z < 1 from hz.2, val z]⟩
  have hf : frontier M = V ∩ {z | u z = 1} := by
    rw [frontier, hM.closure_eq, hi, hEq]
    ext z
    change ((z ∈ V ∧ u z ≤ 1) ∧ ¬ (z ∈ V ∧ u z < 1)) ↔ (z ∈ V ∧ u z = 1)
    constructor <;> rintro ⟨a,b⟩
    · exact ⟨a.1, le_antisymm a.2 (by by_contra! h; exact b ⟨a.1,h⟩)⟩
    · exact ⟨⟨a,b.le⟩,fun h => (lt_irrefl (1:ℝ)) (b ▸ h.2)⟩
  refine ⟨M,V,u,19,?_,hi ▸ hpath.isConnected,hi.symm ▸ hc,hV,hEq,hf,?_,hu,by norm_num,?_,fun z _ => dl z,?_,?_⟩
  · apply IsCompact.of_isClosed_subset (isCompact_closedBall 0 5) hM
    intro z hz
    have hx := hz.1
    have hy := hz.2
    rw [val] at hy
    have hyy := mul_nonneg (show 0 ≤ 40-6*z.re^2-16 by linarith) (sq_nonneg z.im)
    have hy2 : z.im^2 ≤ 1 := by nlinarith [sq_nonneg (z.re^2-1), sq_nonneg (z.im^2)]
    rw [Metric.mem_closedBall, dist_zero_right]
    have hn := norm_le_abs_re_add_abs_im z
    have hxr : |z.re| ≤ 2 := by rw [abs_le]; constructor <;> nlinarith
    have hyr : |z.im| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    linarith
  · intro z hz
    rw [hf] at hz
    exact hreg z ⟨hz.1.le,hz.2.le⟩ hz.2
  · intro z hz
    exact ⟨by linarith [lower z hz.1, sq_nonneg (z.re^2-1)],hz.2⟩
  · refine ⟨1,hp,0,⟨by norm_num,by norm_num [val]⟩,?_,?_,?_,?_⟩
    · ext w; simp [du]
    · ext w; simp [du]
    · refine ⟨⟨1,hp,rfl⟩,?_⟩
      rintro _ ⟨z,hz,rfl⟩
      change u 1 ≤ u z
      have h1 : u 1 = 1/4 := by norm_num [val]
      rw [h1]
      linarith [lower z hz.1, sq_nonneg (z.re^2-1)]
    · norm_num [val]
  · intro h
    have him := h.isPreconnected.image re Complex.continuous_re.continuousOn
    have hzero : (0:ℝ) ∈ re '' {z ∈ M | fderiv ℝ u z = 0} := by
      refine ⟨0,⟨⟨by norm_num,by norm_num [val]⟩,?_⟩,by simp⟩
      ext w; simp [du]
    have hone : (1:ℝ) ∈ re '' {z ∈ M | fderiv ℝ u z = 0} := by
      refine ⟨1,⟨hp,?_⟩,by simp⟩
      ext w; simp [du]
    have hhalf := him.ordConnected.out hzero hone (show (1/2:ℝ) ∈ Icc 0 1 by norm_num)
    obtain ⟨z,hz,he⟩ := hhalf
    rcases (crit z hz.1.1 hz.2).2 with h | h <;> rw [he] at h <;> norm_num at h
