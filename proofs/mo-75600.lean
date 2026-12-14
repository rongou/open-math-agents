import OMAStatements.S_mo_75600

open Set Filter OMA.S_mo_75600
open scoped Topology

namespace OMACounter

noncomputable def rho (z : ℂ) : ℝ := |z.re| + |z.im|
noncomputable def f (t : ℝ) : ℂ := ⟨|4*t-2| - 1, |4*t-3| - |4*t-1| + 4*t - 2⟩
noncomputable def gamma (t : ℝ) : ℂ := AddCircle.liftIco (1 : ℝ) 0 f (t : AddCircle (1 : ℝ))

lemma cast_dist (x t : ℝ) : dist (x : ℂ) (t : ℂ) = dist x t := Complex.ofRealLI.isometry.dist_eq _ _
lemma rho_cont : Continuous rho := Complex.continuous_re.abs.add Complex.continuous_im.abs
lemma rho_smul (a : ℝ) (z : ℂ) : rho (a • z) = |a| * rho z := by
  simp [rho, abs_mul, mul_add]

lemma frontier_diamond : frontier {z | rho z = 1} = {z | rho z = 1} := by
  let K : Set ℂ := {z | rho z = 1}
  have hC : IsClosed K := isClosed_eq rho_cont continuous_const
  rw [show {z | rho z = 1} = K from rfl, frontier_eq_closure_inter_closure, hC.closure_eq]
  apply inter_eq_left.mpr
  intro z hz
  have hseg : openSegment ℝ z (0:ℂ) ⊆ Kᶜ := by
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    simp only [smul_zero, add_zero]
    change rho (a • z) ≠ 1
    rw [rho_smul, abs_of_pos ha, show rho z = 1 from hz, mul_one]
    linarith
  exact closure_mono hseg (segment_subset_closure_openSegment (left_mem_segment ℝ z 0))

lemma f_cont : Continuous f := by
  change Continuous (fun t => Complex.equivRealProdCLM.symm (|4*t-2| - 1, |4*t-3| - |4*t-1| + 4*t - 2))
  fun_prop

lemma endpts : f 0 = f 1 := by
  apply Complex.ext <;> norm_num [f, abs_of_nonpos]

lemma gamma_cont : Continuous gamma :=
  (AddCircle.liftIco_zero_continuous endpts f_cont.continuousOn).comp (AddCircle.continuous_mk' 1)

lemma gamma_period : Function.Periodic gamma 1 := by
  intro t
  simp [gamma]

lemma gamma_eq : EqOn gamma f (Icc 0 1) := by
  intro t ht
  obtain h | h := ht.2.lt_or_eq
  · exact AddCircle.liftIco_zero_coe_apply ⟨ht.1,h⟩
  · subst t
    have hp := gamma_period 0
    rw [zero_add] at hp
    rw [hp, endpts.symm]
    exact AddCircle.liftIco_zero_coe_apply (by norm_num : (0:ℝ) ∈ Ico 0 1)

lemma f_form₁ {t : ℝ} (h : t ∈ Icc 0 (1/4)) : f t = ⟨1-4*t, 4*t⟩ := by
  have ⟨h0,h1⟩ := h
  apply Complex.ext <;> simp only [f]
  all_goals simp only [abs_of_nonpos (by linarith : 4*t-2 ≤ 0), abs_of_nonpos (by linarith : 4*t-3 ≤ 0), abs_of_nonpos (by linarith : 4*t-1 ≤ 0)]; ring

lemma f_form₂ {t : ℝ} (h : t ∈ Icc (1/4) (1/2)) : f t = ⟨1-4*t, 2-4*t⟩ := by
  have ⟨h0,h1⟩ := h
  apply Complex.ext <;> simp only [f]
  all_goals simp only [abs_of_nonpos (by linarith : 4*t-2 ≤ 0), abs_of_nonpos (by linarith : 4*t-3 ≤ 0), abs_of_nonneg (by linarith : 0 ≤ 4*t-1)]; ring

lemma f_form₃ {t : ℝ} (h : t ∈ Icc (1/2) (3/4)) : f t = ⟨4*t-3, 2-4*t⟩ := by
  have ⟨h0,h1⟩ := h
  apply Complex.ext <;> simp only [f]
  all_goals simp only [abs_of_nonneg (by linarith : 0 ≤ 4*t-2), abs_of_nonpos (by linarith : 4*t-3 ≤ 0), abs_of_nonneg (by linarith : 0 ≤ 4*t-1)]; ring

lemma f_form₄ {t : ℝ} (h : t ∈ Icc (3/4) 1) : f t = ⟨4*t-3, 4*t-4⟩ := by
  have ⟨h0,h1⟩ := h
  apply Complex.ext <;> simp only [f]
  all_goals simp only [abs_of_nonneg (by linarith : 0 ≤ 4*t-2), abs_of_nonneg (by linarith : 0 ≤ 4*t-3), abs_of_nonneg (by linarith : 0 ≤ 4*t-1)]; ring

lemma inj : InjOn f (Ico 0 1) := by
  intro a ha b hb hab
  obtain ⟨ha0,ha1⟩ := ha
  obtain ⟨hb0,hb1⟩ := hb
  have helper (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
      (t < 1/4 ∧ f t = ⟨1-4*t, 4*t⟩) ∨ (1/4 ≤ t ∧ t < 1/2 ∧ f t = ⟨1-4*t, 2-4*t⟩) ∨
      (1/2 ≤ t ∧ t < 3/4 ∧ f t = ⟨4*t-3, 2-4*t⟩) ∨ (3/4 ≤ t ∧ f t = ⟨4*t-3, 4*t-4⟩) := by
    by_cases h : t < 1/4
    · exact Or.inl ⟨h, f_form₁ ⟨h0,h.le⟩⟩
    by_cases h' : t < 1/2
    · exact Or.inr (Or.inl ⟨le_of_not_gt h,h', f_form₂ ⟨le_of_not_gt h,h'.le⟩⟩)
    by_cases h'' : t < 3/4
    · exact Or.inr (Or.inr (Or.inl ⟨le_of_not_gt h',h'',f_form₃ ⟨le_of_not_gt h',h''.le⟩⟩))
    exact Or.inr (Or.inr (Or.inr ⟨le_of_not_gt h'',f_form₄ ⟨le_of_not_gt h'',h1.le⟩⟩))
  rcases helper a ha0 ha1 with ⟨_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,h⟩ <;>
    rcases helper b hb0 hb1 with ⟨_,h'⟩ | ⟨_,_,h'⟩ | ⟨_,_,h'⟩ | ⟨_,h'⟩ <;>
    rw [h,h'] at hab <;> injection hab with hre him <;> linarith

lemma image_f : f '' Icc 0 1 = {z | rho z = 1} := by
  ext z
  constructor
  · rintro ⟨t,⟨h0,h1⟩,rfl⟩
    change rho (f t) = 1
    rcases le_or_gt t (1/4) with h | h
    · rw [f_form₁ ⟨h0,h⟩]
      change |1-4*t| + |4*t| = 1
      rw [abs_of_nonneg (by linarith : 0 ≤ 1-4*t), abs_of_nonneg (by linarith : 0 ≤ 4*t)]
      ring
    rcases le_or_gt t (1/2) with h' | h'
    · rw [f_form₂ ⟨h.le,h'⟩]
      change |1-4*t| + |2-4*t| = 1
      rw [abs_of_nonpos (by linarith : 1-4*t ≤ 0), abs_of_nonneg (by linarith : 0 ≤ 2-4*t)]
      ring
    rcases le_or_gt t (3/4) with h'' | h''
    · rw [f_form₃ ⟨h'.le,h''⟩]
      change |4*t-3| + |2-4*t| = 1
      rw [abs_of_nonpos (by linarith : 4*t-3 ≤ 0), abs_of_nonpos (by linarith : 2-4*t ≤ 0)]
      ring
    · rw [f_form₄ ⟨h''.le,h1⟩]
      change |4*t-3| + |4*t-4| = 1
      rw [abs_of_nonneg (by linarith : 0 ≤ 4*t-3), abs_of_nonpos (by linarith : 4*t-4 ≤ 0)]
      ring
  · intro hz
    change |z.re| + |z.im| = 1 at hz
    rcases le_total 0 z.re with hr | hr <;> rcases le_total 0 z.im with hi | hi
    · rw [abs_of_nonneg hr,abs_of_nonneg hi] at hz
      refine ⟨z.im / 4, ⟨by linarith,by linarith⟩, ?_⟩
      rw [f_form₁ ⟨by linarith,by linarith⟩]
      apply Complex.ext <;> dsimp <;> linarith
    · rw [abs_of_nonneg hr,abs_of_nonpos hi] at hz
      refine ⟨(3+z.re)/4, ⟨by linarith,by linarith⟩, ?_⟩
      rw [f_form₄ ⟨by linarith,by linarith⟩]
      apply Complex.ext <;> dsimp <;> linarith
    · rw [abs_of_nonpos hr,abs_of_nonneg hi] at hz
      refine ⟨(1-z.re)/4, ⟨by linarith,by linarith⟩, ?_⟩
      rw [f_form₂ ⟨by linarith,by linarith⟩]
      apply Complex.ext <;> dsimp <;> linarith
    · rw [abs_of_nonpos hr,abs_of_nonpos hi] at hz
      refine ⟨(3+z.re)/4, ⟨by linarith,by linarith⟩, ?_⟩
      rw [f_form₃ ⟨by linarith,by linarith⟩]
      apply Complex.ext <;> dsimp <;> linarith

lemma gamma_jordan : JordanBoundary {z | rho z = 1} gamma := by
  refine ⟨gamma_cont, gamma_period, ?_, ?_⟩
  · intro a ha b hb hab
    exact inj ha hb ((gamma_eq ⟨ha.1,ha.2.le⟩).symm.trans (hab.trans (gamma_eq ⟨hb.1,hb.2.le⟩)))
  · rw [gamma_eq.image_eq, image_f, frontier_diamond]

lemma gamma_piece : PiecewiseC1 gamma := by
  refine ⟨4, fun i => (i.val : ℝ)/4, ?_, by norm_num, by norm_num, ?_⟩
  · intro i j hij
    exact div_lt_div_of_pos_right (by exact_mod_cast (show i.val < j.val from hij)) (by norm_num)
  · intro i
    have H₁ : ContDiff ℝ 1 (fun t : ℝ => (⟨1-4*t,4*t⟩ : ℂ)) := by
      change ContDiff ℝ 1 (fun t : ℝ => Complex.equivRealProdCLM.symm (1-4*t,4*t))
      fun_prop
    have H₂ : ContDiff ℝ 1 (fun t : ℝ => (⟨1-4*t,2-4*t⟩ : ℂ)) := by
      change ContDiff ℝ 1 (fun t : ℝ => Complex.equivRealProdCLM.symm (1-4*t,2-4*t))
      fun_prop
    have H₃ : ContDiff ℝ 1 (fun t : ℝ => (⟨4*t-3,2-4*t⟩ : ℂ)) := by
      change ContDiff ℝ 1 (fun t : ℝ => Complex.equivRealProdCLM.symm (4*t-3,2-4*t))
      fun_prop
    have H₄ : ContDiff ℝ 1 (fun t : ℝ => (⟨4*t-3,4*t-4⟩ : ℂ)) := by
      change ContDiff ℝ 1 (fun t : ℝ => Complex.equivRealProdCLM.symm (4*t-3,4*t-4))
      fun_prop
    have h₁ : EqOn gamma (fun t => (⟨1-4*t,4*t⟩ : ℂ)) (Icc 0 (1/4)) := by
      intro t ht
      have ⟨h0,h1⟩ := ht
      exact (gamma_eq ⟨h0,by linarith⟩).trans (f_form₁ ht)
    have h₂ : EqOn gamma (fun t => (⟨1-4*t,2-4*t⟩ : ℂ)) (Icc (1/4) (1/2)) := by
      intro t ht
      have ⟨h0,h1⟩ := ht
      exact (gamma_eq ⟨by linarith,by linarith⟩).trans (f_form₂ ht)
    have h₃ : EqOn gamma (fun t => (⟨4*t-3,2-4*t⟩ : ℂ)) (Icc (1/2) (3/4)) := by
      intro t ht
      have ⟨h0,h1⟩ := ht
      exact (gamma_eq ⟨by linarith,by linarith⟩).trans (f_form₃ ht)
    have h₄ : EqOn gamma (fun t => (⟨4*t-3,4*t-4⟩ : ℂ)) (Icc (3/4) 1) := by
      intro t ht
      have ⟨h0,h1⟩ := ht
      exact (gamma_eq ⟨by linarith,h1⟩).trans (f_form₄ ht)
    fin_cases i
    · convert H₁.contDiffOn.congr h₁ using 1; norm_num
    · convert H₂.contDiffOn.congr h₂ using 1; norm_num
    · convert H₃.contDiffOn.congr h₃ using 1; norm_num
    · convert H₄.contDiffOn.congr h₄ using 1; norm_num

lemma shifted_inj {δ : ℝ → ℂ} (hp : Function.Periodic δ 1) (hi : InjOn δ (Ico 0 1)) (a : ℝ) : InjOn δ (Ico a (a+1)) := by
  intro x hx y hy hxy
  have h := fun b (z : ℝ) => (toIcoMod_eq_iff (by norm_num : (0:ℝ)<1)).mp (rfl : toIcoMod (by norm_num : (0:ℝ)<1) b z = _)
  have hp' : ∀ b z, δ (toIcoMod (by norm_num : (0:ℝ)<1) b z) = δ z := by
    intro b z
    obtain ⟨_, n, hn⟩ := h b z
    conv_rhs => rw [hn]
    exact ((hp.zsmul n) _).symm
  have hm := hi (by simpa using (h 0 x).1) (by simpa using (h 0 y).1) ((hp' 0 x).trans (hxy.trans (hp' 0 y).symm))
  obtain ⟨_, k, hk⟩ := h 0 x
  obtain ⟨_, l, hl⟩ := h 0 y
  have hs : x = y + (k-l) • (1:ℝ) := by rw [hk, hl, hm, sub_zsmul]; abel
  have hs' : ((k-l : ℤ) : ℝ) = x-y := by rw [hs]; simp
  have : k-l = 0 := by
    have hx1 := hx.1
    have hx2 := hx.2
    have hy1 := hy.1
    have hy2 := hy.2
    have h1 : (-1 : ℝ) < ((k-l : ℤ) : ℝ) := by rw [hs']; linarith
    have h2 : ((k-l : ℤ) : ℝ) < 1 := by rw [hs']; linarith
    have h3 : (-1 : ℤ) < k-l := by exact_mod_cast h1
    have h4 : k-l < (1 : ℤ) := by exact_mod_cast h2
    omega
  simpa [this] using hs

lemma chart_deriv {δ : ℝ → ℂ} (hd : RegularAnalytic δ) (t : ℝ) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, (t : ℂ) ∈ e.source ∧
      ∀ z : ℂ, e z = δ z.re + z.im • (Complex.I * deriv δ t) := by
  let v := deriv δ t
  let E : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 v (hd t).2)
  let F : ℂ → ℂ := fun z => δ z.re + z.im • (Complex.I * v)
  have hh : HasStrictDerivAt δ v t := ((hd t).1.hasStrictFDerivAt).hasStrictDerivAt
  have H1 := hh.hasStrictFDerivAt.comp (t : ℂ) Complex.reCLM.hasStrictFDerivAt
  have H2 := (Complex.imCLM.smulRight (Complex.I * v)).hasStrictFDerivAt (x := (t : ℂ))
  have hE : (ContinuousLinearMap.toSpanSingleton ℝ v ∘SL Complex.reCLM) + Complex.imCLM.smulRight (Complex.I * v) = (E : ℂ →L[ℝ] ℂ) := by
    apply ContinuousLinearMap.ext
    intro z
    simp [E, Complex.real_smul, Units.smul_def, smul_eq_mul]
    calc
      _ = (↑z.re + ↑z.im * Complex.I) * v := by ring
      _ = _ := by rw [Complex.re_add_im]; ring
  have H : HasStrictFDerivAt F (E : ℂ →L[ℝ] ℂ) (t : ℂ) := by
    rw [← hE]
    exact H1.add H2
  exact ⟨H.toOpenPartialHomeomorph F, H.mem_toOpenPartialHomeomorph_source, fun _ => rfl⟩

lemma chart_match {S : Set ℂ} {δ : ℝ → ℂ} (hδ : JordanBoundary S δ) (t : ℝ)
    (e : OpenPartialHomeomorph ℂ ℂ) (he : (t : ℂ) ∈ e.source)
    (hreal : ∀ x : ℝ, e (x : ℂ) = δ x) :
    ∃ r > 0, Metric.ball (t : ℂ) r ⊆ e.source ∧
      ∀ z ∈ Metric.ball (t : ℂ) r, e z ∈ frontier S ↔ z.im = 0 := by
  have hi := shifted_inj hδ.2.1 hδ.2.2.1 (t-1/2)
  obtain ⟨η,hη, hηs⟩ := Metric.isOpen_iff.mp e.open_source _ he
  let a := t - 1/2
  let R := min η (1/4)
  have hR : 0 < R := lt_min hη (by norm_num)
  let B := Icc a (a+1) \ Ioo (t-R) (t+R)
  have hBc : IsCompact B := isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl
  have ht : t ∈ Ico a (a+1) := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hB : δ t ∉ δ '' B := by
    rintro ⟨x,⟨hx,hbad⟩,hxt⟩
    rcases hx.2.lt_or_eq with hxr | rfl
    · have hh := hi ⟨hx.1,hxr⟩ ht hxt
      subst x
      exact hbad ⟨by linarith, by linarith⟩
    · rw [hδ.2.1 a] at hxt
      have hh := hi (show a ∈ Ico a (a+1) from ⟨le_rfl, by linarith⟩) ht hxt
      dsimp [a] at hh
      linarith
  have hopen := (hBc.image hδ.1).isClosed.isOpen_compl
  have hh : e ⁻¹' (δ '' B)ᶜ ∈ 𝓝 (t : ℂ) :=
    e.continuousAt he (hopen.mem_nhds (by rwa [hreal]))
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (Metric.ball_mem_nhds _ hR) hh)
  have hsub' : Metric.ball (t : ℂ) r ⊆ e.source := by
    intro z hz
    apply hηs
    exact Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp (hsub hz).1) (min_le_left _ _))
  refine ⟨r,hr,hsub',?_⟩
  have hcurve : range δ = frontier S := by
    rw [← hδ.2.2.2]
    simpa using (hδ.2.1.image_Icc (by norm_num : (0:ℝ) < 1) 0).symm
  intro z hz
  constructor
  · intro h
    rw [← hcurve, ← hδ.2.1.image_Icc (by norm_num : (0:ℝ) < 1) a] at h
    obtain ⟨x,hx,hxz⟩ := h
    have hnear : x ∈ Ioo (t-R) (t+R) := by
      by_contra hn
      exact (hsub hz).2 ⟨x,⟨hx,hn⟩,hxz⟩
    have hxd : dist (x : ℂ) ↑t < η := by
      rw [cast_dist, Real.dist_eq, abs_lt]
      have h₁ := hnear.1
      have h₂ := hnear.2
      have h₃ : R ≤ η := min_le_left _ _
      constructor <;> linarith
    have hzx := e.injOn (hηs hxd) (hsub' hz) ((hreal x).trans hxz)
    rw [← hzx, Complex.ofReal_im]
  · intro hz0
    have hcast : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hz0]
    rw [← hcast, hreal, ← hcurve]
    exact mem_range_self _

lemma no_line {δ : ℝ → ℂ} (hp : Function.Periodic δ 1) (hc : Continuous δ) (hi : InjOn δ (Ico 0 1)) (a b : ℝ) (hl : ∀ t, (δ t).im = a * (δ t).re + b) : False := by
  have hi' : InjOn (fun t => (δ t).re) (Ico 0 1) := by
    intro x hx y hy hxy
    change (δ x).re = (δ y).re at hxy
    apply hi hx hy
    exact Complex.ext hxy (by rw [hl, hl, hxy])
  have h0 : (0:ℝ) ∈ Ico 0 1 := by norm_num
  have hm : (1/2:ℝ) ∈ Ico 0 1 := by norm_num
  have hne : (δ 0).re ≠ (δ (1/2)).re := fun e => (by norm_num : (0:ℝ) ≠ 1/2) (hi' h0 hm e)
  have hh : (δ 1).re = (δ 0).re := congrArg Complex.re (by simpa using hp 0)
  let c := ((δ 0).re + (δ (1/2)).re)/2
  have hcon := Complex.continuous_re.comp hc
  have hia : c ∈ uIcc (δ 0).re (δ (1/2)).re := by
    rw [uIcc]
    rcases le_total (δ 0).re (δ (1/2)).re with h | h
    · rw [inf_eq_left.mpr h, sup_eq_right.mpr h]
      constructor <;> dsimp [c] <;> linarith
    · rw [inf_eq_right.mpr h, sup_eq_left.mpr h]
      constructor <;> dsimp [c] <;> linarith
  have hib : c ∈ uIcc (δ (1/2)).re (δ 1).re := by rwa [hh, uIcc_comm]
  obtain ⟨x,hx,hxc⟩ := (intermediate_value_uIcc (a := (0:ℝ)) (b := 1/2) hcon.continuousOn) hia
  obtain ⟨y,hy,hyc⟩ := (intermediate_value_uIcc (a := (1/2:ℝ)) (b := 1) hcon.continuousOn) hib
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hx
  rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at hy
  change (δ x).re = c at hxc
  change (δ y).re = c at hyc
  have hx' : x < 1/2 := by
    rcases hx.2.lt_or_eq with h | rfl
    · exact h
    dsimp [c] at hxc
    exfalso
    apply hne
    linarith
  have hy' : y < 1 := by
    rcases hy.2.lt_or_eq with h | rfl
    · exact h
    rw [hh] at hyc
    dsimp [c] at hyc
    exfalso
    apply hne
    linarith
  have := hi' ⟨hx.1,by linarith⟩ ⟨by have := hy.1; linarith,hy'⟩ (hxc.trans hyc.symm)
  have := hy.1
  linarith

lemma no_level_arc {S : Set ℂ} {δ : ℝ → ℂ} (hδ : JordanBoundary S δ) (hd : RegularAnalytic δ)
    {t : ℝ} (h : ∀ᶠ x in 𝓝 t, rho (δ x) = 1) : False := by
  let p : ℝ → ℝ := fun x => (δ x).re + (δ x).im - 1
  let q : ℝ → ℝ := fun x => (δ x).re - (δ x).im - 1
  let r : ℝ → ℝ := fun x => -(δ x).re + (δ x).im - 1
  let s : ℝ → ℝ := fun x => -(δ x).re - (δ x).im - 1
  have reA (x : ℝ) : AnalyticAt ℝ (fun y => (δ y).re) x := (Complex.reCLM.analyticAt (δ x)).comp (hd x).1
  have imA (x : ℝ) : AnalyticAt ℝ (fun y => (δ y).im) x := (Complex.imCLM.analyticAt (δ x)).comp (hd x).1
  have hp : AnalyticOnNhd ℝ p univ := fun x _ => ((reA x).add (imA x)).sub analyticAt_const
  have hq : AnalyticOnNhd ℝ q univ := fun x _ => ((reA x).sub (imA x)).sub analyticAt_const
  have hr : AnalyticOnNhd ℝ r univ := fun x _ => ((reA x).neg.add (imA x)).sub analyticAt_const
  have hs : AnalyticOnNhd ℝ s univ := fun x _ => (((reA x).neg).sub (imA x)).sub analyticAt_const
  have hpq : AnalyticOnNhd ℝ (p*q) univ := hp.mul hq
  have hrs : AnalyticOnNhd ℝ (r*s) univ := hr.mul hs
  have hz : (p*q)*(r*s) =ᶠ[𝓝 t] 0 := by
    filter_upwards [h] with x hx
    dsimp [rho] at hx
    change (p x*q x)*(r x*s x) = 0
    rcases le_total 0 (δ x).re with h1 | h1 <;> rcases le_total 0 (δ x).im with h2 | h2
    · have : p x = 0 := by rw [abs_of_nonneg h1, abs_of_nonneg h2] at hx; dsimp [p]; linarith
      simp [this]
    · have : q x = 0 := by rw [abs_of_nonneg h1, abs_of_nonpos h2] at hx; dsimp [q]; linarith
      simp [this]
    · have : r x = 0 := by rw [abs_of_nonpos h1, abs_of_nonneg h2] at hx; dsimp [r]; linarith
      simp [this]
    · have : s x = 0 := by rw [abs_of_nonpos h1, abs_of_nonpos h2] at hx; dsimp [s]; linarith
      simp [this]
  have hzero := (hpq.mul hrs).eq_of_eventuallyEq analyticOnNhd_const hz
  have aux {f g : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) (hg : AnalyticOnNhd ℝ g univ)
      (hh : f*g = 0) : f = 0 ∨ g = 0 := by
    have h' := hf.eq_zero_or_eq_zero_of_mul_eq_zero hg (fun x _ => congrFun hh x) isPreconnected_univ
    exact h'.imp (fun h => funext fun x => h x (mem_univ x)) (fun h => funext fun x => h x (mem_univ x))
  rcases aux hpq hrs hzero with H | H
  · rcases aux hp hq H with H | H
    · apply no_line hδ.2.1 hδ.1 hδ.2.2.1 (-1) 1
      intro x
      have Hx := congrFun H x
      change (δ x).re + (δ x).im - 1 = 0 at Hx
      linarith
    · apply no_line hδ.2.1 hδ.1 hδ.2.2.1 1 (-1)
      intro x
      have Hx := congrFun H x
      change (δ x).re - (δ x).im - 1 = 0 at Hx
      linarith
  · rcases aux hr hs H with H | H
    · apply no_line hδ.2.1 hδ.1 hδ.2.2.1 1 1
      intro x
      have Hx := congrFun H x
      change -(δ x).re + (δ x).im - 1 = 0 at Hx
      linarith
    · apply no_line hδ.2.1 hδ.1 hδ.2.2.1 (-1) (-1)
      intro x
      have Hx := congrFun H x
      change -(δ x).re - (δ x).im - 1 = 0 at Hx
      linarith

lemma side_closure {S U V : Set ℂ} (hS : IsClosed S) (hoU : IsOpen U) (hoV : IsOpen V)
    (hcov : Sᶜ = U ∪ V) (hUV : Disjoint U V)
    (e : OpenPartialHomeomorph ℂ ℂ) {t r : ℝ}
    (hsub : Metric.ball (t : ℂ) r ⊆ e.source)
    (haxis : ∀ z ∈ Metric.ball (t : ℂ) r, e z ∈ frontier S ↔ z.im = 0)
    (L : ℂ →ₗ[ℝ] ℝ) (hL : ∀ z, 0 < L z → z.im ≠ 0)
    {y : ℂ} (hy : y ∈ Metric.ball (t : ℂ) r) (hyL : 0 < L y) (hyU : e y ∈ U)
    {z : ℂ} (hz : z ∈ Metric.ball (t : ℂ) r) (hzL : L z = 0) :
    e z ∈ closure U := by
  let B := Metric.ball (t : ℂ) r ∩ {w | 0 < L w}
  have hB : Convex ℝ B := (convex_ball _ _).inter ((convex_Ioi (0:ℝ)).linear_preimage L)
  have hBu : e '' B ⊆ U := by
    have hBconn : IsPreconnected (e '' B) := hB.isPreconnected.image e (e.continuousOn.mono (fun w hw => hsub hw.1))
    have hdis : Disjoint U (V ∪ interior S) := by
      rw [disjoint_union_right]
      refine ⟨hUV, disjoint_left.mpr (fun x hx hx' => ?_)⟩
      have hh : x ∈ Sᶜ := by rw [hcov]; exact Or.inl hx
      exact hh (interior_subset hx')
    have hne : ((e '' B) ∩ U).Nonempty := ⟨e y,⟨y,⟨hy,hyL⟩,rfl⟩,hyU⟩
    refine IsPreconnected.subset_left_of_subset_union hoU (hoV.union isOpen_interior) hdis ?_ hne hBconn
    rintro _ ⟨w,⟨hw,hwl⟩,rfl⟩
    have hnf : e w ∉ frontier S := fun hf => hL w hwl ((haxis w hw).1 hf)
    rw [frontier, hS.closure_eq] at hnf
    by_cases hmem : e w ∈ S
    · exact Or.inr (Or.inr (by by_contra hc; exact hnf ⟨hmem,hc⟩))
    · have hmem' : e w ∈ Sᶜ := hmem
      rw [hcov] at hmem'
      exact hmem'.elim Or.inl (fun h => Or.inr (Or.inl h))
  have hseg : openSegment ℝ z y ⊆ B := by
    rintro w ⟨a,b,ha,hb,hab,rfl⟩
    refine ⟨convex_ball (t : ℂ) r hz hy ha.le hb.le hab,?_⟩
    change 0 < L (a • z + b • y)
    rw [map_add, map_smul, map_smul, hzL, smul_zero, zero_add, smul_eq_mul]
    exact mul_pos hb hyL
  apply (e.continuousAt (hsub hz)).continuousWithinAt.mem_closure _ (fun w hw => hBu (mem_image_of_mem e hw))
  exact closure_mono hseg (segment_subset_closure_openSegment (left_mem_segment ℝ z y))

lemma axis_closure {S U V : Set ℂ} (hS : IsClosed S) (hoU : IsOpen U) (hoV : IsOpen V)
    (hcov : Sᶜ = U ∪ V) (hUV : Disjoint U V)
    (e : OpenPartialHomeomorph ℂ ℂ) {t r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball (t : ℂ) r ⊆ e.source)
    (haxis : ∀ z ∈ Metric.ball (t : ℂ) r, e z ∈ frontier S ↔ z.im = 0)
    (hU : e (t : ℂ) ∈ closure U) (hV : e (t : ℂ) ∈ closure V) :
    ∀ z ∈ Metric.ball (t : ℂ) r, z.im = 0 → e z ∈ closure U ∩ closure V := by
  have he := hsub (Metric.mem_ball_self hr)
  have hn := e.image_mem_nhds he (Metric.ball_mem_nhds (t : ℂ) hr)
  obtain ⟨_, ⟨y,hy,rfl⟩,hyU⟩ := mem_closure_iff_nhds.mp hU _ hn
  obtain ⟨_, ⟨w,hw,rfl⟩,hwV⟩ := mem_closure_iff_nhds.mp hV _ hn
  have hnz (z : ℂ) (hz : z ∈ Metric.ball (t : ℂ) r) (hz' : e z ∈ U ∪ V) : z.im ≠ 0 := by
    intro hz0
    have hzS : e z ∈ S := by rw [← hS.closure_eq]; exact frontier_subset_closure ((haxis z hz).2 hz0)
    rw [← hcov] at hz'
    exact hz' hzS
  intro z hz hz0
  have hpos : ∀ p : ℂ, 0 < Complex.imLm p → p.im ≠ 0 := fun p hp => ne_of_gt hp
  have hneg : ∀ p : ℂ, 0 < (-Complex.imLm) p → p.im ≠ 0 := by intro p hp; change 0 < -p.im at hp; linarith
  have hh : Sᶜ = V ∪ U := hcov.trans (union_comm _ _)
  exact ⟨(lt_or_gt_of_ne (hnz y hy (Or.inl hyU))).elim
      (fun h => side_closure hS hoU hoV hcov hUV e hsub haxis (-Complex.imLm) hneg hy (by change 0 < -y.im; linarith) hyU hz (by change -z.im = 0; simp [hz0]))
      (fun h => side_closure hS hoU hoV hcov hUV e hsub haxis Complex.imLm hpos hy h hyU hz hz0),
    (lt_or_gt_of_ne (hnz w hw (Or.inr hwV))).elim
      (fun h => side_closure hS hoV hoU hh hUV.symm e hsub haxis (-Complex.imLm) hneg hw (by change 0 < -w.im; linarith) hwV hz (by change -z.im = 0; simp [hz0]))
      (fun h => side_closure hS hoV hoU hh hUV.symm e hsub haxis Complex.imLm hpos hw h hwV hz hz0)⟩

lemma common_closure {S : Set ℂ} (hS : IsClosed S) (hF : IsPreconnected (frontier S))
    (hK : {z | rho z = 1} ⊆ S) (hx : ∃ x ∉ S, rho x < 1) (hy : ∃ y ∉ S, 1 < rho y) :
    ∃ q ∈ frontier S, q ∈ closure (Sᶜ ∩ {z | rho z < 1}) ∧ q ∈ closure (Sᶜ ∩ {z | 1 < rho z}) := by
  let U : Set ℂ := Sᶜ ∩ {z | rho z < 1}
  let V : Set ℂ := Sᶜ ∩ {z | 1 < rho z}
  have hC : closure U ⊆ {z | rho z ≤ 1} := closure_minimal (fun z hz => (show rho z < 1 from hz.2).le) (isClosed_le rho_cont continuous_const)
  have hD : closure V ⊆ {z | 1 ≤ rho z} := closure_minimal (fun z hz => (show 1 < rho z from hz.2).le) (isClosed_le continuous_const rho_cont)
  have hoU : IsOpen U := hS.isOpen_compl.inter (isOpen_lt rho_cont continuous_const)
  have hoV : IsOpen V := hS.isOpen_compl.inter (isOpen_lt continuous_const rho_cont)
  have hc : Sᶜ = U ∪ V := by
    ext z
    constructor
    · intro hz
      rcases lt_or_gt_of_ne (show rho z ≠ 1 from fun h => hz (hK h)) with h | h
      · exact Or.inl ⟨hz,h⟩
      · exact Or.inr ⟨hz,h⟩
    · exact fun h => h.elim And.left And.left
  have hcov : frontier S ⊆ closure U ∪ closure V := by
    rw [frontier_eq_closure_inter_closure, hc, closure_union]
    exact inter_subset_right
  obtain ⟨x,hx,hx'⟩ := hx
  obtain ⟨y,hy,hy'⟩ := hy
  have hu : (frontier U).Nonempty := nonempty_frontier_iff.mpr ⟨⟨x,hx,hx'⟩, fun h => by
    have hm : y ∈ U := h.symm ▸ mem_univ y
    exact hy'.not_gt hm.2⟩
  have hv : (frontier V).Nonempty := nonempty_frontier_iff.mpr ⟨⟨y,hy,hy'⟩, fun h => by
    have hm : x ∈ V := h.symm ▸ mem_univ x
    exact hx'.not_gt hm.2⟩
  have hfu : frontier U ⊆ frontier S := by
    rw [hoU.frontier_eq, frontier_eq_closure_inter_closure, hS.closure_eq]
    intro z hz
    have hZ : rho z ≤ 1 := hC hz.1
    refine ⟨?_,closure_mono (show U ⊆ Sᶜ from inter_subset_left) hz.1⟩
    by_contra hn
    rcases hZ.lt_or_eq with h | h
    · exact hz.2 ⟨hn,h⟩
    · exact hn (hK h)
  have hfv : frontier V ⊆ frontier S := by
    rw [hoV.frontier_eq, frontier_eq_closure_inter_closure, hS.closure_eq]
    intro z hz
    have hZ : 1 ≤ rho z := hD hz.1
    refine ⟨?_,closure_mono (show V ⊆ Sᶜ from inter_subset_left) hz.1⟩
    by_contra hn
    rcases hZ.lt_or_eq with h | h
    · exact hz.2 ⟨hn,h⟩
    · exact hn (hK h.symm)
  by_contra! hn
  have hdis : frontier S ∩ (closure U ∩ closure V) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact hn z hz.1 hz.2.1 hz.2.2
  rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hF) _ _ isClosed_closure isClosed_closure hcov hdis with hh | hh
  · obtain ⟨q,hq⟩ := hv
    exact hn q (hfv hq) (hh (hfv hq)) (frontier_subset_closure hq)
  · obtain ⟨q,hq⟩ := hu
    exact hn q (hfu hq) (frontier_subset_closure hq) (hh (hfu hq))

lemma obstruction {S : Set ℂ} {δ : ℝ → ℂ} (hS : IsClosed S) (hδ : JordanBoundary S δ)
    (hd : RegularAnalytic δ) (hK : {z | rho z = 1} ⊆ S)
    (hx : ∃ x ∉ S, rho x < 1) (hy : ∃ y ∉ S, 1 < rho y) : False := by
  have hF : IsPreconnected (frontier S) := by
    rw [← hδ.2.2.2]
    exact isPreconnected_Icc.image _ hδ.1.continuousOn
  obtain ⟨q,hq,hqU,hqV⟩ := common_closure hS hF hK hx hy
  obtain ⟨t,_,rfl⟩ := hδ.2.2.2.symm ▸ hq
  obtain ⟨e,he,hform⟩ := chart_deriv hd t
  have hreal (x : ℝ) : e (x : ℂ) = δ x := by simp [hform]
  obtain ⟨r,hr,hsub,haxis⟩ := chart_match hδ t e he hreal
  let U : Set ℂ := Sᶜ ∩ {z | rho z < 1}
  let V : Set ℂ := Sᶜ ∩ {z | 1 < rho z}
  have hoU : IsOpen U := hS.isOpen_compl.inter (isOpen_lt rho_cont continuous_const)
  have hoV : IsOpen V := hS.isOpen_compl.inter (isOpen_lt continuous_const rho_cont)
  have hc : Sᶜ = U ∪ V := by
    ext z
    constructor
    · intro hz
      rcases lt_or_gt_of_ne (show rho z ≠ 1 from fun h => hz (hK h)) with h | h
      · exact Or.inl ⟨hz,h⟩
      · exact Or.inr ⟨hz,h⟩
    · exact fun h => h.elim And.left And.left
  have hdis : Disjoint U V := disjoint_left.mpr fun _ hu hv => (show rho _ < 1 from hu.2).not_gt hv.2
  have hcU : closure U ⊆ {z | rho z ≤ 1} := closure_minimal (fun z hz => (show rho z < 1 from hz.2).le) (isClosed_le rho_cont continuous_const)
  have hcV : closure V ⊆ {z | 1 ≤ rho z} := closure_minimal (fun z hz => (show 1 < rho z from hz.2).le) (isClosed_le continuous_const rho_cont)
  have ha := axis_closure hS hoU hoV hc hdis e hr hsub haxis (by rwa [hreal]) (by rwa [hreal])
  apply no_level_arc hδ hd (t := t)
  filter_upwards [Metric.ball_mem_nhds t hr] with x hx
  have hmem : (x : ℂ) ∈ Metric.ball (t : ℂ) r := by
    rw [Metric.mem_ball, cast_dist]
    exact hx
  have hh := ha (x : ℂ) hmem (Complex.ofReal_im x)
  rw [hreal] at hh
  exact le_antisymm (hcU hh.1) (hcV hh.2)

end OMACounter

open OMACounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75600.main) := by
  intro h
  let K : Set ℂ := {z | rho z = 1}
  have hcK : IsCompact K ∧ IsConnected K := by
    dsimp only [K]
    rw [← image_f]
    exact ⟨isCompact_Icc.image f_cont, (isConnected_Icc (by norm_num : (0:ℝ) ≤ 1)).image _ f_cont.continuousOn⟩
  obtain ⟨Ks,γ,δ,hγ,hδ,hp,ho,hm,hcap,hs,hlim⟩ := h K hcK.1 hcK.2 ⟨gamma,gamma_jordan,gamma_piece⟩
  have hsub : ∀ n, K ⊆ Ks n := fun n z hz => mem_iInter.mp (hcap.symm ▸ hz) n
  have hout (z : ℂ) (hz : z ∉ K) : ∃ n, z ∉ Ks n := by
    by_contra! hh
    exact hz (hcap ▸ mem_iInter.mpr hh)
  obtain ⟨m,hm₀⟩ := hout 0 (by norm_num [K,rho])
  obtain ⟨n,hn₂⟩ := hout 2 (by norm_num [K,rho])
  let k := max m n
  exact obstruction (hs k).1.isClosed (hδ k) (hs k).2.1 (hsub k)
    ⟨0, fun hz => hm₀ (hm (le_max_left m n) hz), by norm_num [rho]⟩
    ⟨2, fun hz => hn₂ (hm (le_max_right m n) hz), by norm_num [rho]⟩
