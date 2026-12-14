import OMAStatements.S_mo_476585

open Set Filter Complex MeasureTheory OMA.S_mo_476585
open scoped BigOperators

namespace OMA

abbrev ud : Set ℂ := Metric.ball 0 1
noncomputable def cap (x : ℝ) := Real.sqrt (1-x^2)
lemma cap_cont : Continuous cap := by unfold cap; fun_prop
lemma cap_nonneg (x : ℝ) : 0 ≤ cap x := Real.sqrt_nonneg _
lemma cap_sq {x : ℝ} (h : -1 ≤ x) (h' : x ≤ 1) : cap x ^ 2 = 1-x^2 :=
  Real.sq_sqrt (by nlinarith [mul_nonneg (show 0 ≤ 1-x by linarith) (show 0 ≤ 1+x by linarith)])
lemma cap_pos {x : ℝ} (h : -1 < x) (h' : x < 1) : 0 < cap x :=
  Real.sqrt_pos.2 (by nlinarith [mul_pos (show 0 < 1-x by linarith) (show 0 < 1+x by linarith)])
lemma cap_le (x : ℝ) : cap x ≤ 1 := (Real.sqrt_le_left (by norm_num)).2 (by nlinarith)
lemma cap_endpoint : cap (-1) = 0 ∧ cap 1 = 0 := by norm_num [cap]

lemma geom_iff (z : ℂ) : (‖z‖ < 1 ↔ -1 < z.re ∧ z.re < 1 ∧ -cap z.re < z.im ∧ z.im < cap z.re) ∧
    (‖z‖ = 1 ↔ -1 ≤ z.re ∧ z.re ≤ 1 ∧ (z.im = -cap z.re ∨ z.im = cap z.re)) := by
  have hn := Complex.sq_norm z
  rw [Complex.normSq_apply] at hn
  have hc := cap_nonneg z.re
  constructor
  · constructor
    · intro h
      have hsq : z.re^2 + z.im^2 < 1 := by nlinarith [norm_nonneg z, sq_nonneg z.re, sq_nonneg z.im]
      have hl : -1 < z.re := by linarith [Complex.abs_re_le_norm z, neg_le_abs z.re]
      have hr : z.re < 1 := by linarith [Complex.abs_re_le_norm z, le_abs_self z.re]
      have hcs := cap_sq hl.le hr.le
      refine ⟨hl,hr,?_,?_⟩
      · by_contra! hh
        nlinarith [mul_self_le_mul_self hc (show cap z.re ≤ -z.im by linarith)]
      · by_contra! hh
        nlinarith [mul_self_le_mul_self hc hh]
    · rintro ⟨h₁,h₂,h₃,h₄⟩
      have hcs := cap_sq h₁.le h₂.le
      have hmul := mul_pos (sub_pos.mpr h₄) (show 0 < cap z.re + z.im by linarith)
      by_contra! hh
      nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hh]
  · constructor
    · intro h
      have hl : -1 ≤ z.re := by linarith [Complex.abs_re_le_norm z, neg_le_abs z.re]
      have hr : z.re ≤ 1 := by linarith [Complex.abs_re_le_norm z, le_abs_self z.re]
      refine ⟨hl,hr,?_⟩
      have hcs := cap_sq hl hr
      have hzero : (z.im + cap z.re) * (z.im - cap z.re) = 0 := by rw [h] at hn; nlinarith
      rcases mul_eq_zero.mp hzero with hh | hh
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro ⟨h₁,h₂,h₃⟩
      have hcs := cap_sq h₁ h₂
      have hh : ‖z‖ ^ 2 = 1 := by rcases h₃ with h | h <;> rw [h] at hn <;> nlinarith
      nlinarith [norm_nonneg z]

lemma geom_disk (z : ℂ) : z ∈ ud ↔ -1 < z.re ∧ z.re < 1 ∧ -cap z.re < z.im ∧ z.im < cap z.re := by
  rw [Metric.mem_ball,dist_zero_right,(geom_iff z).1]

noncomputable def vertical (f k : ℝ → ℝ) (hf : Continuous f) (hk : Continuous k)
    (hp : ∀ x, 0 < k x) : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.re,f z.re + k z.re * z.im⟩
  invFun z := ⟨z.re,(z.im-f z.re) / k z.re⟩
  left_inv z := by apply Complex.ext <;> simp [ne_of_gt (hp _)]
  right_inv z := by apply Complex.ext <;> simp [mul_div_cancel₀, ne_of_gt (hp _)]
  continuous_toFun := by
    change Continuous (fun z : ℂ => Complex.equivRealProdCLM.symm (z.re, f z.re + k z.re * z.im))
    exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)
  continuous_invFun := by
    change Continuous (fun z : ℂ => Complex.equivRealProdCLM.symm (z.re, (z.im-f z.re) / k z.re))
    apply Complex.equivRealProdCLM.symm.continuous.comp
    refine Complex.continuous_re.prodMk (Continuous.div (by fun_prop) (by fun_prop) ?_)
    exact fun z => ne_of_gt (hp z.re)

lemma disk_domain : IsBoundedSimplyConnectedDomain ud := by
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, ?_⟩
  letI : ContractibleSpace ud := (convex_ball (0 : ℂ) 1).contractibleSpace (Metric.nonempty_ball.2 one_pos)
  exact SimplyConnectedSpace.ofContractible ud

lemma region_domain (e : ℂ ≃ₜ ℂ) : IsBoundedSimplyConnectedDomain (e '' ud) := by
  refine ⟨e.isOpenMap _ Metric.isOpen_ball, ?_, (e.isSimplyConnected_image).2 disk_domain.2.2⟩
  exact ((isCompact_closedBall (0 : ℂ) 1).image e.continuous).isBounded.subset
      (image_mono Metric.ball_subset_closedBall)

lemma region_circle (e : ℂ ≃ₜ ℂ) : range (fun c : Circle => e c) = frontier (e '' ud) := by
  rw [← e.isHomeomorph.image_frontier, frontier_ball (0 : ℂ) one_ne_zero]
  ext z
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨c,c.2,rfl⟩
  · rintro ⟨c,hc,rfl⟩
    exact ⟨⟨c,hc⟩,rfl⟩

lemma region_jordan (e : ℂ ≃ₜ ℂ) : IsJordanCurve (frontier (e '' ud)) :=
  ⟨fun c => e c, e.continuous.comp continuous_subtype_val, e.injective.comp Subtype.val_injective, region_circle e⟩

lemma mem_vertical_disk {f k : ℝ → ℝ} (hf : Continuous f) (hk : Continuous k) (hp : ∀ x, 0 < k x)
    (z : ℂ) : z ∈ vertical f k hf hk hp '' ud ↔ -1 < z.re ∧ z.re < 1 ∧
      f z.re - k z.re * cap z.re < z.im ∧ z.im < f z.re + k z.re * cap z.re := by
  rw [← Homeomorph.preimage_symm]
  change (vertical f k hf hk hp).symm z ∈ ud ↔ _
  rw [geom_disk]
  change (-1 < z.re ∧ z.re < 1 ∧ -cap z.re < (z.im-f z.re) / k z.re ∧
      (z.im-f z.re) / k z.re < cap z.re) ↔ _
  rw [lt_div_iff₀ (hp _), div_lt_iff₀ (hp _)]
  constructor <;> rintro ⟨hl,hr,ha,hb⟩ <;> exact ⟨hl,hr,by linarith,by linarith⟩

lemma mem_vertical_frontier {f k : ℝ → ℝ} (hf : Continuous f) (hk : Continuous k) (hp : ∀ x, 0 < k x)
    (z : ℂ) : z ∈ frontier (vertical f k hf hk hp '' ud) ↔ -1 ≤ z.re ∧ z.re ≤ 1 ∧
      (z.im = f z.re - k z.re * cap z.re ∨ z.im = f z.re + k z.re * cap z.re) := by
  rw [← (vertical f k hf hk hp).isHomeomorph.image_frontier, ← Homeomorph.preimage_symm]
  change _ ∈ frontier (Metric.ball (0 : ℂ) 1) ↔ _
  rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right, (geom_iff _).2]
  change (-1 ≤ z.re ∧ z.re ≤ 1 ∧ ((z.im-f z.re) / k z.re = -cap z.re ∨
      (z.im-f z.re) / k z.re = cap z.re)) ↔ _
  simp only [div_eq_iff (ne_of_gt (hp _))]
  constructor <;> rintro ⟨hl,hr,ha | hb⟩ <;> exact ⟨hl,hr,by first | exact Or.inl (by linarith) | exact Or.inr (by linarith)⟩

noncomputable def outerMap : ℂ ≃ₜ ℂ := vertical cap (fun _ => 2) cap_cont continuous_const (by norm_num)
noncomputable def upperMap : ℂ ≃ₜ ℂ := vertical (fun x => 2*cap x) (fun _ => 1) (continuous_const.mul cap_cont) continuous_const (by norm_num)
noncomputable def outer : Set ℂ := outerMap '' ud
noncomputable def upper : Set ℂ := upperMap '' ud

lemma mem_outer (z : ℂ) : z ∈ outer ↔ -1 < z.re ∧ z.re < 1 ∧ -cap z.re < z.im ∧ z.im < 3*cap z.re := by
  unfold outer outerMap
  rw [mem_vertical_disk]
  have he (x : ℝ) : cap x - 2*cap x = -cap x := by ring
  have he' (x : ℝ) : cap x + 2*cap x = 3*cap x := by ring
  simp only [he,he']

lemma mem_upper (z : ℂ) : z ∈ upper ↔ -1 < z.re ∧ z.re < 1 ∧ cap z.re < z.im ∧ z.im < 3*cap z.re := by
  unfold upper upperMap
  rw [mem_vertical_disk]
  have he (x : ℝ) : 2*cap x - 1*cap x = cap x := by ring
  have he' (x : ℝ) : 2*cap x + 1*cap x = 3*cap x := by ring
  simp only [he,he']

lemma outer_rect : IsRectifiableJordanCurve (frontier outer) := by
  refine ⟨fun c => outerMap c, outerMap.continuous.comp continuous_subtype_val,
    outerMap.injective.comp Subtype.val_injective, region_circle outerMap, ?_⟩
  let R := fun z : ℂ => Complex.equivRealProdCLM.symm (z.re, |z.im|+(z.im+z.im))
  have hL : ∃ C, LipschitzWith C R := by
    have hi := Complex.imCLM.lipschitz
    have hr := Complex.reCLM.lipschitz
    have ha : LipschitzWith 1 (abs : ℝ → ℝ) := LipschitzWith.of_dist_le_mul (by
      intro x y; simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y)
    exact ⟨_, Complex.equivRealProdCLM.symm.lipschitz.comp (hr.prodMk ((ha.comp hi).add (hi.add hi)))⟩
  obtain ⟨C,hC⟩ := hL
  have hv := (hC.comp (lipschitzWith_circleMap 0 1)).comp_boundedVariationOn
    (BoundedVariationOn.id_Icc 0 (2*Real.pi))
  have he : (fun θ : ℝ => outerMap (Circle.exp θ : Circle)) = R ∘ circleMap 0 1 := by
    funext θ
    have h (z : ℂ) (hz : ‖z‖ = 1) : cap z.re = |z.im| := by
      rcases ((geom_iff z).2.1 hz).2.2 with h | h
      · rw [h, abs_neg, abs_of_nonneg (cap_nonneg _)]
      · rw [h, abs_of_nonneg (cap_nonneg _)]
    have hc : (↑(Circle.exp θ) : ℂ) = circleMap 0 1 θ := by simp [Circle.coe_exp, circleMap]
    simp only [hc]
    apply Complex.ext
    · rfl
    · change cap (circleMap 0 1 θ).re + 2*(circleMap 0 1 θ).im = |(circleMap 0 1 θ).im|+((circleMap 0 1 θ).im+(circleMap 0 1 θ).im)
      rw [h _ (by simp),two_mul]
  rw [he]
  exact hv

noncomputable def arc (t : ℝ) : ℂ := Complex.exp ((↑(Real.pi * (1-t)) : ℂ) * I)
lemma arc_cont : Continuous arc := by unfold arc; fun_prop
lemma angle_der (t : ℝ) : HasDerivAt (fun s : ℝ => (↑(Real.pi * (1-s)) : ℂ)*I) (-(Real.pi : ℂ)*I) t := by
  have h : HasDerivAt (fun s : ℝ => Real.pi * (1-s)) (-Real.pi) t := by
    simpa using ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).const_mul Real.pi
  simpa using h.ofReal_comp.mul_const I
lemma arc_der (t : ℝ) : HasDerivAt arc (-(Real.pi : ℂ)* I * arc t) t := by
  have h := (Complex.hasDerivAt_exp _).scomp t (angle_der t)
  change HasDerivAt arc ((-(Real.pi:ℂ)*I) • arc t) t at h
  rwa [smul_eq_mul] at h
lemma arc_norm (t : ℝ) : ‖arc t‖ = 1 := by unfold arc; rw [Complex.norm_exp]; simp

noncomputable def arcPath : Path (-1 : ℂ) 1 where
  toFun t := arc t
  continuous_toFun := arc_cont.comp continuous_subtype_val
  source' := by simp [arc, Complex.exp_pi_mul_I]
  target' := by simp [arc]
lemma arc_eq : EqOn arcPath.extend arc (Icc 0 1) := by intro t ht; exact Path.extend_apply arcPath ht
lemma arc_event {t : ℝ} (ht : t ∈ Ioo 0 1) : arcPath.extend =ᶠ[nhds t] arc := by
  have h : ∀ᶠ x in nhds t, x ∈ Ioo (0:ℝ) 1 := isOpen_Ioo.mem_nhds ht
  exact h.mono fun x hx => arc_eq (Ioo_subset_Icc_self hx)
lemma arc_ana : AnalyticOnNhd ℝ arcPath.extend (Ioo 0 1) := by
  intro t ht
  let b := fun z : ℂ => Complex.exp ((Real.pi : ℂ) * (1-z)*I)
  have h : Differentiable ℂ b := by dsimp [b]; fun_prop
  have ha : AnalyticAt ℂ b (t:ℂ) := (h.differentiableOn (s := univ)).analyticOnNhd isOpen_univ _ (mem_univ _)
  have hc : AnalyticAt ℝ Complex.ofRealCLM t := Complex.ofRealCLM.analyticAt _
  have hb : AnalyticAt ℝ b (t:ℂ) := ha.restrictScalars
  have h' : AnalyticAt ℝ arc t := by unfold arc; simpa [b,Function.comp_def] using hb.comp hc
  exact h'.congr (arc_event ht).symm
lemma arc_inj : InjOn arcPath.extend (Icc 0 1) := by
  intro a ha b hb hab
  rw [arc_eq ha, arc_eq hb] at hab
  have he (t : ℝ) : arc t = circleMap 0 1 (Real.pi * (1-t)) := by simp [arc,circleMap]
  rw [he,he] at hab
  have hh := eq_of_circleMap_eq one_ne_zero (show |Real.pi*(1-a)-(Real.pi*(1-b))| < 2*Real.pi by
    apply abs_lt.2
    have h₁ := mul_nonneg Real.pi_pos.le ha.1
    have h₂ := mul_nonneg Real.pi_pos.le hb.1
    have h₃ := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ha.2)
    have h₄ := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hb.2)
    constructor <;> nlinarith [Real.pi_pos]) hab
  exact sub_right_inj.1 (mul_left_cancel₀ Real.pi_ne_zero hh)

abbrev crosscut : Set ℂ := arcPath.extend '' Ioo 0 1
abbrev closedCut : Set ℂ := crosscut ∪ {(-1:ℂ), 1}

lemma crosscut_sphere (z : ℂ) : z ∈ crosscut ↔ ‖z‖ = 1 ∧ 0 < z.im := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    rw [arc_eq (Ioo_subset_Icc_self ht)]
    refine ⟨arc_norm _,?_⟩
    have he : arc t = circleMap 0 1 (Real.pi * (1-t)) := by simp [arc,circleMap]
    rw [he,circleMap_zero_im,one_mul]
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (sub_pos.mpr ht.2)) (by nlinarith [mul_pos Real.pi_pos ht.1])
  · rintro ⟨hn,hi⟩
    have hp : 0 < z.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hi.le)
      (fun h => hi.ne' (Complex.arg_eq_zero_iff.1 h.symm).2)
    have hq : z.arg < Real.pi := Complex.arg_lt_pi_iff.2 (Or.inr hi.ne')
    let t := 1-z.arg/Real.pi
    have ht : t ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr ((div_lt_one Real.pi_pos).2 hq), by dsimp [t]; linarith [div_pos hp Real.pi_pos]⟩
    refine ⟨t,ht,?_⟩
    rw [arc_eq (Ioo_subset_Icc_self ht)]
    have he : Real.pi*(1-t) = z.arg := by dsimp [t]; field_simp [Real.pi_ne_zero]; ring
    let c : Circle := ⟨z, by change z ∈ Metric.sphere 0 1; simpa [Metric.mem_sphere, dist_zero_right] using hn⟩
    have hc := congrArg (fun w : Circle => (w:ℂ)) (Circle.exp_arg c)
    simpa [arc,he,Circle.coe_exp,c] using hc

lemma crosscut_geom (z : ℂ) : z ∈ crosscut ↔ -1 < z.re ∧ z.re < 1 ∧ z.im = cap z.re := by
  rw [crosscut_sphere, (geom_iff z).2]
  constructor
  · rintro ⟨⟨hl,hr,he | he⟩,hi⟩
    · linarith [cap_nonneg z.re]
    · have hcap : 0 < cap z.re := he ▸ hi
      refine ⟨lt_of_le_of_ne hl ?_,lt_of_le_of_ne hr ?_,he⟩
      · intro h; rw [← h,cap_endpoint.1] at hcap; exact lt_irrefl _ hcap
      · intro h; rw [h,cap_endpoint.2] at hcap; exact lt_irrefl _ hcap
  · rintro ⟨hl,hr,he⟩
    exact ⟨⟨hl.le,hr.le,Or.inr he⟩,he.trans_gt (cap_pos hl hr)⟩

lemma cut_outer : crosscut ⊆ outer := by
  intro z hz
  obtain ⟨hl,hr,hh⟩ := (crosscut_geom z).1 hz
  exact (mem_outer z).2 ⟨hl,hr,by linarith [cap_pos hl hr],by linarith [cap_pos hl hr]⟩

lemma split_outer : outer \ crosscut = upper ∪ ud := by
  ext z
  simp only [Set.mem_sdiff,mem_union,mem_outer,mem_upper,crosscut_geom,geom_disk]
  constructor
  · rintro ⟨⟨hl,hr,ha,hb⟩,he⟩
    rcases lt_or_gt_of_ne (fun h => he ⟨hl,hr,h⟩) with h | h
    · exact Or.inr ⟨hl,hr,ha,h⟩
    · exact Or.inl ⟨hl,hr,h,hb⟩
  · rintro (⟨hl,hr,h₁,h₂⟩ | ⟨hl,hr,h₁,h₂⟩)
    · exact ⟨⟨hl,hr,by linarith [cap_pos hl hr],h₂⟩,fun h => (ne_of_gt h₁) h.2.2⟩
    · exact ⟨⟨hl,hr,h₁,by linarith [cap_pos hl hr]⟩,fun h => (ne_of_lt h₂) h.2.2⟩

lemma sides_disjoint : Disjoint upper ud := by
  apply disjoint_left.2
  intro z hz hw
  have h₁ := (mem_upper z).1 hz
  have h₂ := (geom_disk z).1 hw
  linarith [h₁.2.2.1,h₂.2.2.2]

lemma cut_frontiers : crosscut ⊆ frontier upper ∧ crosscut ⊆ frontier ud := by
  constructor
  · intro z hz
    obtain ⟨hl,hr,he⟩ := (crosscut_geom z).1 hz
    apply (mem_vertical_frontier _ _ _ _).2
    exact ⟨hl.le,hr.le,Or.inl (by change z.im = 2*cap z.re - 1*cap z.re; linarith)⟩
  · intro z hz
    change z ∈ frontier (Metric.ball (0:ℂ) 1)
    rw [frontier_ball (0:ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right]
    exact ((crosscut_sphere z).1 hz).1

lemma arc_side (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    let n := I * deriv arcPath.extend t
    n ≠ 0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Ioo (0:ℝ) ε,
      arcPath.extend t + (s : ℂ) * n ∈ upper ∧ arcPath.extend t - (s : ℂ) * n ∈ ud := by
  have hh := ((arc_der t).congr_of_eventuallyEq (arc_event ht)).deriv
  have hn : I * deriv arcPath.extend t = (Real.pi : ℂ) * arc t := by
    rw [hh]
    calc
      _ = -((Real.pi:ℂ)*(I*I)*arc t) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  rw [hn,arc_eq (Ioo_subset_Icc_self ht)]
  refine ⟨mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (exp_ne_zero _),?_⟩
  have hmem : arc t ∈ outer := cut_outer ⟨t,ht,arc_eq (Ioo_subset_Icc_self ht)⟩
  have hop : IsOpen outer := (region_domain outerMap).1
  have hcont : Continuous (fun s : ℝ => ((1+s*Real.pi:ℝ):ℂ)*arc t) := by fun_prop
  have hc : ∀ᶠ s : ℝ in nhds 0, ((1+s*Real.pi:ℝ):ℂ)*arc t ∈ outer :=
    hcont.continuousAt (by simpa using hop.mem_nhds hmem)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.1 (show {s : ℝ | ((1+s*Real.pi:ℝ):ℂ)*arc t ∈ outer} ∈ nhds 0 from hc)
  refine ⟨min δ (1/Real.pi),lt_min hδ (by positivity),?_⟩
  intro s hs
  have hs₁ := hs.1
  have hs₂ : s < δ := hs.2.trans_le (min_le_left _ _)
  have hs₃ : s*Real.pi < 1 := (lt_div_iff₀ Real.pi_pos).1 (hs.2.trans_le (min_le_right _ _))
  have hs₄ := mul_pos hs₁ Real.pi_pos
  constructor
  · have he : arc t + (s:ℂ)*((Real.pi:ℂ)*arc t) = ((1+s*Real.pi:ℝ):ℂ)*arc t := by push_cast; ring
    rw [he]
    let z := ((1+s*Real.pi:ℝ):ℂ)*arc t
    have hz : z ∈ outer := hδ' (by simpa [Real.dist_eq,abs_of_pos hs₁] using hs₂)
    obtain ⟨hl,hr,ha,hb⟩ := (mem_outer z).1 hz
    apply (mem_upper z).2
    refine ⟨hl,hr,?_,hb⟩
    have hz' : 1 < ‖z‖ := by dsimp [z]; rw [norm_mul,arc_norm,mul_one,norm_real,Real.norm_of_nonneg]; all_goals linarith
    have hnle : cap z.re ≤ z.im := by
      by_contra! hh'
      exact (not_lt_of_ge hz'.le) ((geom_iff z).1.2 ⟨hl,hr,ha,hh'⟩)
    refine lt_of_le_of_ne hnle ?_
    intro h
    exact (ne_of_gt hz') ((geom_iff z).2.2 ⟨hl.le,hr.le,Or.inr h.symm⟩)
  · have he : arc t - (s:ℂ)*((Real.pi:ℂ)*arc t) = ((1-s*Real.pi:ℝ):ℂ)*arc t := by push_cast; ring
    rw [he,Metric.mem_ball,dist_zero_right,norm_mul,arc_norm,mul_one,norm_real,Real.norm_of_nonneg]; all_goals linarith

noncomputable def continuation (z : ℂ) : ℂ :=
  Complex.log (1-z) - Complex.log (1+z) - (Real.pi : ℂ)*I

noncomputable def primitive (z : ℂ) (t : ℝ) : ℂ :=
  (↑(Real.pi * (1-t)) : ℂ)*I + Complex.log (1-z / arc t)

lemma primitive_der {z : ℂ} (hz : ‖z‖ < 1) (t : ℝ) :
    HasDerivAt (primitive z) ((arc t - z)⁻¹ * (-(Real.pi : ℂ)*I * arc t)) t := by
  have hne : arc t ≠ 0 := exp_ne_zero _
  have hne' : arc t - z ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he, arc_norm] at hz
    exact lt_irrefl _ hz
  have h : 1-z / arc t ∈ slitPlane := by
    rw [sub_eq_add_neg]
    apply Complex.mem_slitPlane_of_norm_lt_one
    simpa [norm_div, arc_norm] using hz
  have h₃ := (hasDerivAt_const t (1 : ℂ)).sub ((hasDerivAt_const t z).div (arc_der t) hne)
  have h₄ := (Complex.hasDerivAt_log h).scomp t h₃
  have hv : HasDerivAt (primitive z) _ t := (angle_der t).add h₄
  have he : -(Real.pi : ℂ)*I + (0 - (0 * arc t - z * (-(Real.pi : ℂ)*I*arc t)) / arc t^2) • (1-z/arc t)⁻¹ =
      (arc t - z)⁻¹ * (-(Real.pi : ℂ)*I * arc t) := by
    have hn2 : 1-z/arc t ≠ 0 := slitPlane_ne_zero h
    rw [smul_eq_mul]
    field_simp [hne, hne', hn2]
    <;> ring
  rwa [he] at hv

lemma continuation_integral {z : ℂ} (hz : z ∈ ud) :
    HasCauchyIntegral arcPath (fun _ => (2 : ℂ) * (Real.pi : ℂ) * I) z (continuation z) := by
  have hz' : ‖z‖ < 1 := by simpa using hz
  unfold HasCauchyIntegral
  let Q := fun ab : ℝ × ℝ => primitive z ab.2 - primitive z ab.1
  have hc : Continuous (primitive z) := continuous_iff_continuousAt.2 fun t => (primitive_der hz' t).continuousAt
  have hcont : Continuous Q := (hc.comp continuous_snd).sub (hc.comp continuous_fst)
  have hval : Q (0,1) = continuation z := by
    simp [Q, primitive, continuation, arc, Complex.exp_pi_mul_I, sub_eq_add_neg, add_assoc]
    <;> ring
  rw [← hval]
  refine Tendsto.congr' ?_ hcont.continuousAt.continuousWithinAt
  apply eventually_nhdsWithin_of_forall
  intro ab hab
  symm
  rcases ab with ⟨a,b⟩
  change 0 < a ∧ a < b ∧ b < 1 at hab
  let P := (Path.segment a b).map arcPath.extend.continuous
  let T := fun t : ℝ => a+(b-a)*t
  have hT : ∀ t ∈ Icc (0:ℝ) 1, T t ∈ Icc (0:ℝ) 1 := by
    intro t ht
    have h₀ := mul_nonneg (sub_nonneg.mpr hab.2.1.le) ht.1
    have h₁ := mul_nonneg (sub_nonneg.mpr hab.2.1.le) (sub_nonneg.mpr ht.2)
    exact ⟨by dsimp [T]; linarith [hab.1], by dsimp [T]; linarith [hab.2.2]⟩
  have hP : EqOn P.extend (arc ∘ T) (Icc 0 1) := by
    intro t ht
    rw [Path.extend_apply P ht]
    change arcPath.extend ((Path.segment a b) ⟨t,ht⟩) = arc (T t)
    have h : (Path.segment a b) ⟨t,ht⟩ = T t := by simp [Path.segment, AffineMap.lineMap_apply, T]; ring
    rw [h]
    exact arc_eq (hT t ht)
  let G := (2 : ℂ) * (Real.pi : ℂ) * I
  have hG : G ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  let J := fun t : ℝ => (↑(b-a) : ℂ) * ((arc (T t)-z)⁻¹ * (-(Real.pi : ℂ)*I * arc (T t)))
  have ht' (t : ℝ) : HasDerivAt T (b-a) t := by simpa [T] using ((hasDerivAt_id t).const_mul (b-a)).const_add a
  have hJ (t : ℝ) : HasDerivAt (primitive z ∘ T) (J t) t := by
    simpa only [J,Complex.real_smul] using (primitive_der hz' _).scomp t (ht' t)
  have hn (t : ℝ) : arc (T t) - z ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, arc_norm] at hz'
    exact lt_irrefl _ hz'
  have hcJ : Continuous J := by
    have hct : Continuous (arc ∘ T) := arc_cont.comp (by dsimp [T]; fun_prop)
    have hci : Continuous fun t => (arc (T t) - z)⁻¹ := (hct.sub continuous_const).inv₀ hn
    exact continuous_const.mul (hci.mul (continuous_const.mul hct))
  change G⁻¹ * curveIntegral (fun ζ : ℂ => (G / (ζ-z)) • ContinuousLinearMap.id ℂ ℂ) P = Q (a,b)
  rw [curveIntegral_def]
  have he : (∫ t : ℝ in 0..1, curveIntegralFun (fun ζ : ℂ => (G / (ζ-z)) • ContinuousLinearMap.id ℂ ℂ) P t) =
      ∫ t : ℝ in 0..1, G * J t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hv : HasDerivWithinAt (arc ∘ T) ((↑(b-a) : ℂ) * (-(Real.pi : ℂ)*I * arc (T t))) (Icc 0 1) t := by
      simpa only [Complex.real_smul] using ((arc_der _).scomp t (ht' t)).hasDerivWithinAt
    have hd := (hv.congr hP (hP ht)).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    simp [curveIntegralFun, hP ht, hd, J, div_eq_mul_inv]
    <;> ring
  rw [he, intervalIntegral.integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hG, one_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hJ t) (hcJ.intervalIntegrable _ _)]
  simp [Q, T]

lemma continuation_diff {z : ℂ} (h : -1 < z.re ∧ z.re < 1) : DifferentiableAt ℂ continuation z := by
  have h₁ : 1-z ∈ slitPlane := Or.inl (by simp; linarith [h.2])
  have h₂ : 1+z ∈ slitPlane := Or.inl (by simp; linarith [h.1])
  have hd₁ : DifferentiableAt ℂ (fun w : ℂ => 1-w) z := by fun_prop
  have hd₂ : DifferentiableAt ℂ (fun w : ℂ => 1+w) z := by fun_prop
  exact (((Complex.hasDerivAt_log h₁).differentiableAt.comp z hd₁).sub
    ((Complex.hasDerivAt_log h₂).differentiableAt.comp z hd₂)).sub_const _

lemma continuation_lower {z : ℂ} (h : 0 < z.im) : Real.pi ≤ ‖continuation z‖ := by
  have h₁ : (1-z).arg ≤ 0 := by
    apply le_of_not_ge
    intro hh
    have := Complex.arg_nonneg_iff.mp hh
    simp at this
    linarith
  have h₂ : 0 ≤ (1+z).arg := Complex.arg_nonneg_iff.mpr (by simpa using h.le)
  have h₃ : (continuation z).im ≤ -Real.pi := by simp [continuation,Complex.log_im]; linarith
  simpa only [neg_neg] using (neg_le_neg h₃).trans ((neg_le_abs _).trans (Complex.abs_im_le_norm _))

lemma continuation_hardy {p : ℝ} (hp : 0 < p) (hp' : p < 1) : HardySmirnov p ud continuation := by
  have hd : DifferentiableOn ℂ continuation ud := by
    intro z hz
    have hh := (geom_disk z).1 hz
    exact (continuation_diff ⟨hh.1,hh.2.1⟩).differentiableWithinAt
  refine ⟨hp,hd,id, bijOn_id _, differentiableOn_id, by simp, 1+4*Real.log 2+3*Real.pi, ?_⟩
  intro r hr
  have hid (w : ℂ) : deriv id w = 1 := (hasDerivAt_id w).deriv
  simp only [id_eq,hid,norm_one,mul_one]
  let L₁ := fun z : ℂ => Real.log ‖1-z‖
  let L₂ := fun z : ℂ => Real.log ‖1+z‖
  let M := 1+4*Real.log 2+3*Real.pi
  have hne (z : ℂ) (hz : ‖z‖ < 1) : 1-z ≠ 0 ∧ 1+z ≠ 0 := by
    constructor
    · intro h; have := sub_eq_zero.mp h; rw [← this, norm_one] at hz; exact lt_irrefl _ hz
    · intro h
      have hz' : z = -1 := by linear_combination h
      rw [hz', norm_neg, norm_one] at hz
      exact lt_irrefl _ hz
  have hclosed (z : ℂ) (hz : z ∈ Metric.closedBall 0 |r|) : ‖z‖ < 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,abs_of_pos hr.1] at hz
    exact hz.trans_lt hr.2
  have hb₁ : Real.circleAverage L₁ 0 r = 0 := by
    have ha : AnalyticOnNhd ℂ (fun z : ℂ => 1-z) (Metric.closedBall 0 |r|) := analyticOnNhd_const.sub analyticOnNhd_id
    simpa [L₁] using ha.circleAverage_log_norm_of_ne_zero (fun z hz => (hne z (hclosed z hz)).1)
  have hb₂ : Real.circleAverage L₂ 0 r = 0 := by
    have ha : AnalyticOnNhd ℂ (fun z : ℂ => 1+z) (Metric.closedBall 0 |r|) := analyticOnNhd_const.add analyticOnNhd_id
    simpa [L₂] using ha.circleAverage_log_norm_of_ne_zero (fun z hz => (hne z (hclosed z hz)).2)
  have hrD (t : ℝ) : ‖circleMap 0 r t‖ < 1 := by simpa [abs_of_pos hr.1] using hr.2
  have hA (z : ℂ) (hz : ‖z‖ < 1) : ‖continuation z‖ ^ p ≤ M - L₁ z - L₂ z := by
    have hb {w : ℂ} (hw : w ≠ 0) (hw' : ‖w‖ ≤ 2) : ‖Complex.log w‖ ≤ 2*Real.log 2 - Real.log ‖w‖ + Real.pi := by
      have hlog := Real.log_le_log (norm_pos_iff.mpr hw) hw'
      have hlog' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have h₁ : |Real.log ‖w‖| ≤ 2*Real.log 2 - Real.log ‖w‖ := abs_le.2 ⟨by linarith, by linarith⟩
      have h₂ := Complex.norm_le_abs_re_add_abs_im (Complex.log w)
      rw [Complex.log_re, Complex.log_im] at h₂
      linarith [abs_arg_le_pi w]
    have h₂ := hb (hne z hz).1 (by linarith [norm_sub_le (1:ℂ) z, norm_one (α := ℂ)])
    have h₃ := hb (hne z hz).2 (by linarith [norm_add_le (1:ℂ) z, norm_one (α := ℂ)])
    have h₄ := norm_sub_le (Complex.log (1-z)) (Complex.log (1+z))
    have h₅ := norm_sub_le (Complex.log (1-z)-Complex.log (1+z)) ((Real.pi : ℂ)*I)
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg Real.pi_pos.le] at h₅
    have h₆ : ‖continuation z‖ ^ p ≤ 1 + ‖continuation z‖ := by
      rcases le_total ‖continuation z‖ 1 with h | h
      · have := Real.rpow_le_one (norm_nonneg _) h hp.le
        linarith [norm_nonneg (continuation z)]
      · have := Real.rpow_le_rpow_of_exponent_le h hp'.le
        rw [Real.rpow_one] at this
        linarith
    dsimp [continuation, M, L₁, L₂] at *
    linarith
  let c := circleMap 0 r
  have hc : Continuous c := continuous_circleMap 0 r
  have hc₁ : Continuous (L₁ ∘ c) := ((continuous_const.sub hc).norm).log (fun t => norm_ne_zero_iff.mpr (hne _ (hrD t)).1)
  have hc₂ : Continuous (L₂ ∘ c) := ((continuous_const.add hc).norm).log (fun t => norm_ne_zero_iff.mpr (hne _ (hrD t)).2)
  have hc₃ : Continuous (continuation ∘ c) := by
    apply continuous_iff_continuousAt.2
    intro t
    exact (hd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (by simpa [c] using hrD t))).comp hc.continuousAt
  have hi₃ : Continuous (fun t : ℝ => ‖continuation (c t)‖ ^ p) := hc₃.norm.rpow_const (fun _ => Or.inr hp.le)
  have hconst : Continuous (fun _ : ℝ => M) := continuous_const
  have hcomp := intervalIntegral.integral_mono_on (μ := volume) Real.two_pi_pos.le
    (hi₃.intervalIntegrable 0 (2*Real.pi))
    (((hconst.sub hc₁).sub hc₂).intervalIntegrable 0 (2*Real.pi))
    (fun t _ => hA (c t) (hrD t))
  change (∫ t in 0..2*Real.pi, ‖continuation (c t)‖ ^ p) ≤ (∫ t in 0..2*Real.pi, (M - (L₁ ∘ c) t) - (L₂ ∘ c) t) at hcomp
  have he₂ : (∫ t in 0..2*Real.pi, (M - (L₁ ∘ c) t) - (L₂ ∘ c) t) =
      (∫ t in 0..2*Real.pi, M - (L₁ ∘ c) t) - ∫ t in 0..2*Real.pi, (L₂ ∘ c) t :=
    intervalIntegral.integral_sub ((hconst.sub hc₁).intervalIntegrable _ _) (hc₂.intervalIntegrable _ _)
  have he₁ : (∫ t in 0..2*Real.pi, M - (L₁ ∘ c) t) =
      (∫ _ : ℝ in 0..2*Real.pi, M) - ∫ t in 0..2*Real.pi, (L₁ ∘ c) t :=
    intervalIntegral.integral_sub (hconst.intervalIntegrable _ _) (hc₁.intervalIntegrable _ _)
  rw [he₂,he₁] at hcomp
  simp only [Real.circleAverage_def, smul_eq_mul] at hb₁ hb₂ ⊢
  have h₁ := (mul_eq_zero.mp hb₁).resolve_left (inv_ne_zero Real.two_pi_pos.ne')
  have h₂ := (mul_eq_zero.mp hb₂).resolve_left (inv_ne_zero Real.two_pi_pos.ne')
  change (∫ t in 0..2*Real.pi, (L₁ ∘ c) t) = 0 at h₁
  change (∫ t in 0..2*Real.pi, (L₂ ∘ c) t) = 0 at h₂
  rw [h₁, h₂, sub_zero, sub_zero, intervalIntegral.integral_const, sub_zero] at hcomp
  have hh := mul_le_mul_of_nonneg_left hcomp (inv_nonneg.mpr Real.two_pi_pos.le)
  change (2*Real.pi)⁻¹ * (∫ t in 0..2*Real.pi, ‖continuation (c t)‖ ^ p) ≤ M
  simpa [smul_eq_mul, ← mul_assoc, Real.two_pi_pos.ne'] using hh

noncomputable def teeth (x : ℝ) := min |x| (1/2) * ((1-Real.cos (2*Real.pi / x))/2)
lemma teeth_bnd (x : ℝ) : 0 ≤ teeth x ∧ teeth x ≤ min |x| (1/2) := by
  have h₀ : 0 ≤ min |x| (1/2) := le_min (abs_nonneg x) (by norm_num)
  have h₁ := Real.cos_le_one (2*Real.pi/x)
  have h₂ := Real.neg_one_le_cos (2*Real.pi/x)
  exact ⟨mul_nonneg h₀ (by linarith), mul_le_of_le_one_right h₀ (by linarith)⟩
lemma teeth_cont : Continuous teeth := by
  apply continuous_iff_continuousAt.2
  intro x
  by_cases hx : x = 0
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε,hε,?_⟩
    intro y hy
    have ht := teeth_bnd y
    simp only [Real.dist_eq, sub_zero] at hy
    have h0 : teeth 0 = 0 := by simp [teeth]
    rw [h0,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact (ht.2.trans (min_le_left _ _)).trans_lt hy
  · unfold teeth
    refine ((continuous_abs.min continuous_const).continuousAt).mul ?_
    exact ((continuousAt_const.sub (Real.continuous_cos.continuousAt.comp (continuousAt_const.div continuousAt_id hx))).div_const 2)

noncomputable def wall (n : ℕ) : ℝ := 1/(↑n+8)
noncomputable def peak (n : ℕ) : ℝ := 1/(↑n+8+1/2)
lemma peak_pos (n : ℕ) : 0 < peak n := by unfold peak; positivity
lemma strip_width (n : ℕ) : wall (n+1) < peak n ∧ peak n < wall n := by
  simp only [wall,peak,Nat.cast_add,Nat.cast_one]
  constructor <;> apply one_div_lt_one_div_of_lt <;> linarith [Nat.cast_nonneg (α := ℝ) n]
lemma peak_le (n : ℕ) : peak n ≤ 1/8 := by
  unfold peak; apply one_div_le_one_div_of_le (by norm_num); linarith [Nat.cast_nonneg (α := ℝ) n]
lemma strips_disj : Pairwise (fun n m => Disjoint (Ioo (wall (n+1)) (wall n)) (Ioo (wall (m+1)) (wall m))) := by
  have hm : Antitone wall := by
    intro m n h
    unfold wall
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Nat.add_le_add_right h 8))
  intro n m hn
  rcases lt_or_gt_of_ne hn with h | h
  · exact disjoint_left.2 fun a ha hb => (not_lt_of_ge (hm h)) (ha.1.trans hb.2)
  · exact disjoint_left.2 fun a ha hb => (not_lt_of_ge (hm h)) (hb.1.trans ha.2)
lemma teeth_wall (n : ℕ) : teeth (wall n) = 0 := by
  have h : 2*Real.pi / wall n = (↑(n+8) : ℝ) * (2*Real.pi) := by
    unfold wall; push_cast; field_simp
  rw [teeth,h,Real.cos_nat_mul_two_pi]
  ring
lemma teeth_peak (n : ℕ) : teeth (peak n) = peak n := by
  have h : 2*Real.pi / peak n = Real.pi + (↑(n+8) : ℝ) * (2*Real.pi) := by
    unfold peak; push_cast; field_simp; ring
  rw [teeth,h,Real.cos_add_nat_mul_two_pi,Real.cos_pi,abs_of_pos (peak_pos n),min_eq_left (by linarith [peak_le n])]
  ring
lemma heights_diverge : Tendsto (fun N => ∑ n ∈ Finset.range N, peak n / 4) atTop atTop := by
  apply tendsto_atTop_mono (f := fun N => (∑ n ∈ Finset.range N, (1:ℝ)/(↑n+1)) / 36)
  · intro N
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro n _
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hl : (1:ℝ) / (↑n+1) / 36 = (1 / (9*(↑n+1))) / 4 := by
      field_simp [show (↑n : ℝ)+1 ≠ 0 by positivity]
      norm_num
    rw [hl]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    unfold peak
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · simpa only [div_eq_mul_inv] using Real.tendsto_sum_range_one_div_nat_succ_atTop.atTop_mul_const (by norm_num : 0 < (36:ℝ)⁻¹)

noncomputable def roughK (x : ℝ) := (1+teeth x)/2
lemma roughK_cont : Continuous roughK := (continuous_const.add teeth_cont).div_const 2
lemma roughK_pos (x : ℝ) : 0 < roughK x := by unfold roughK; linarith [(teeth_bnd x).1]
noncomputable def roughMap : ℂ ≃ₜ ℂ := vertical (fun x => (1+roughK x)*cap x) roughK
  ((continuous_const.add roughK_cont).mul cap_cont) roughK_cont roughK_pos
noncomputable def rough : Set ℂ := roughMap '' ud
lemma rough_lower (x : ℝ) : (1+roughK x)*cap x - roughK x*cap x = cap x := by ring
lemma rough_upper (x : ℝ) : (1+roughK x)*cap x + roughK x*cap x = (2+teeth x)*cap x := by unfold roughK; ring
lemma mem_rough (z : ℂ) : z ∈ rough ↔ -1 < z.re ∧ z.re < 1 ∧ cap z.re < z.im ∧ z.im < (2+teeth z.re)*cap z.re := by
  unfold rough roughMap
  rw [mem_vertical_disk]
  simp only [rough_lower,rough_upper]
lemma front_rough (z : ℂ) : z ∈ frontier rough ↔ -1 ≤ z.re ∧ z.re ≤ 1 ∧ (z.im = cap z.re ∨ z.im = (2+teeth z.re)*cap z.re) := by
  unfold rough roughMap
  rw [mem_vertical_frontier]
  simp only [rough_lower,rough_upper]
lemma rough_roof {x : ℝ} (h : 0 < cap x) : cap x < (2+teeth x)*cap x ∧ (2+teeth x)*cap x < 3*cap x := by
  have h₁ := (teeth_bnd x).1
  have h₂ := (teeth_bnd x).2.trans (min_le_right _ _)
  exact ⟨by nlinarith [mul_nonneg h₁ h.le], mul_lt_mul_of_pos_right (by linarith) h⟩
lemma rough_sub : rough ⊆ upper := by
  intro z hz
  obtain ⟨hl,hr,hd,hu⟩ := (mem_rough z).1 hz
  exact (mem_upper z).2 ⟨hl,hr,hd,hu.trans (rough_roof (cap_pos hl hr)).2⟩
lemma closedCut_geom (z : ℂ) : z ∈ closedCut ↔ -1 ≤ z.re ∧ z.re ≤ 1 ∧ z.im = cap z.re := by
  constructor
  · intro h
    rcases (Set.mem_union _ _ _).1 h with h | h
    · obtain ⟨hl,hr,hm⟩ := (crosscut_geom z).1 h
      exact ⟨hl.le,hr.le,hm⟩
    · simp only [mem_insert_iff,mem_singleton_iff] at h
      rcases h with rfl | rfl <;> norm_num [cap_endpoint.1,cap_endpoint.2]
  · rintro ⟨hl,hr,hm⟩
    by_cases h₁ : -1 = z.re
    · right; left
      apply Complex.ext
      · simpa using h₁.symm
      · rw [hm,← h₁,cap_endpoint.1]; simp
    by_cases h₂ : z.re = 1
    · right; right
      apply Complex.ext
      · simpa using h₂
      · rw [hm,h₂,cap_endpoint.2]; simp
    exact Or.inl ((crosscut_geom z).2 ⟨lt_of_le_of_ne hl h₁,lt_of_le_of_ne hr h₂,hm⟩)
lemma rough_cut : closedCut ⊆ frontier rough := by
  intro z hz
  obtain ⟨hl,hr,hm⟩ := (closedCut_geom z).1 hz
  exact (front_rough z).2 ⟨hl,hr,Or.inl hm⟩
lemma rough_off_cut : frontier rough \ closedCut ⊆ upper := by
  intro z hz
  obtain ⟨hl,hr,hm⟩ := (front_rough z).1 hz.1
  have hn : z.im ≠ cap z.re := fun h => hz.2 ((closedCut_geom z).2 ⟨hl,hr,h⟩)
  have ht := hm.resolve_left hn
  have hc : cap z.re ≠ 0 := by intro h; apply hn; rw [ht,h,mul_zero]
  have hl' : -1 < z.re := lt_of_le_of_ne hl (fun h => hc (h ▸ cap_endpoint.1))
  have hr' : z.re < 1 := lt_of_le_of_ne hr (fun h => hc (h.symm ▸ cap_endpoint.2))
  exact (mem_upper z).2 ⟨hl',hr',by rw [ht]; exact (rough_roof (cap_pos hl' hr')).1, by rw [ht]; exact (rough_roof (cap_pos hl' hr')).2⟩
lemma rough_column (n : ℕ) (y : ℝ) (hy : y ∈ Icc 2 (2+peak n/4)) : (⟨peak n,y⟩ : ℂ) ∈ rough := by
  have hx := peak_pos n
  have hxl := peak_le n
  have hl : -1 < peak n := by linarith
  have hr : peak n < 1 := by linarith
  apply (mem_rough _).2
  change -1 < peak n ∧ peak n < 1 ∧ cap (peak n) < y ∧ y < (2+teeth (peak n))*cap (peak n)
  refine ⟨hl,hr,by linarith [cap_le (peak n),hy.1],?_⟩
  rw [teeth_peak]
  have hcs := cap_sq hl.le hr.le
  have hb : 1-(peak n)^2 ≤ cap (peak n) := by nlinarith [mul_nonneg (cap_nonneg (peak n)) (sub_nonneg.mpr (cap_le (peak n)))]
  have hlow := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2+peak n by linarith)
  have hsq : (peak n)^2 ≤ peak n/8 := by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hxl)]
  have hcube : (peak n)^3 ≤ (peak n)^2/8 := by nlinarith [mul_nonneg (sq_nonneg (peak n)) (sub_nonneg.mpr hxl)]
  linarith [show (2+peak n)*(1-(peak n)^2) = 2+peak n-2*(peak n)^2-(peak n)^3 by ring,hy.2]
lemma rough_wall (n : ℕ) (y : ℝ) (hy : y ∈ Icc 2 (2+peak n/4)) : (⟨wall n,y⟩ : ℂ) ∉ rough := by
  intro h
  have hh : y < (2+teeth (wall n))*cap (wall n) := ((mem_rough _).1 h).2.2.2
  rw [teeth_wall,add_zero] at hh
  linarith [cap_le (wall n),hy.1]

lemma length_bound {f : ℝ → ℂ} {g : ℝ → ℝ} (hd : ∀ t, DifferentiableAt ℝ f t)
    (hg : Continuous g) (hg₀ : ∀ t, 0 ≤ g t) (hb : ∀ t, ‖deriv f t‖ ≤ g t)
    {T : ℝ} : Measure.hausdorffMeasure 1 (f '' Icc 0 T) ≤ ENNReal.ofReal (∫ t in 0..T, g t) := by
  classical
  let L := fun x => ∫ t in 0..x, g t
  have hdist (x y : ℝ) : dist (f x) (f y) ≤ dist (L x) (L y) := by
    suffices H : ∀ x y : ℝ, x ≤ y → dist (f x) (f y) ≤ dist (L x) (L y) by
      rcases le_total x y with h | h
      · exact H x y h
      · simpa [dist_comm] using H y x h
    intro a b hab
    have he : L b - L a = ∫ t in a..b, g t := by
      have h := intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (μ := volume) 0 a) (hg.intervalIntegrable a b)
      dsimp [L]
      linarith
    have hn := intervalIntegral.integral_nonneg (μ := volume) hab (fun t _ => hg₀ t)
    have h := norm_sub_le_integral_of_norm_deriv_le_of_le hab
      ((fun t _ => (hd t).continuousAt.continuousWithinAt) : ContinuousOn f (Icc a b))
      ((fun t _ => (hd t).differentiableWithinAt) : DifferentiableOn ℝ f (Ioo a b))
      (Eventually.of_forall fun t _ => hb t) (hg.intervalIntegrable a b)
    rw [dist_comm (f a), dist_eq_norm, dist_comm (L a), Real.dist_eq, he, abs_of_nonneg hn]
    exact h
  have hm : Monotone L := by
    intro x y hxy
    have ha := intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (μ := volume) 0 x) (hg.intervalIntegrable x y)
    have hb' := intervalIntegral.integral_nonneg (μ := volume) hxy (fun t _ => hg₀ t)
    dsimp [L]; linarith
  let R := L '' Icc 0 T
  let pick (y : ℝ) := if h : y ∈ R then Classical.choose h else 0
  have hp {y : ℝ} (hy : y ∈ R) : L (pick y) = y := by simpa [pick, dif_pos hy] using (Classical.choose_spec hy).2
  let F := f ∘ pick
  have hF : LipschitzOnWith 1 F R := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa [F, hp hx, hp hy] using hdist (pick x) (pick y)
  have hs : f '' Icc 0 T ⊆ F '' R := by
    rintro _ ⟨x,hx,rfl⟩
    have hx' : L x ∈ R := mem_image_of_mem _ hx
    refine ⟨L x,hx',?_⟩
    apply dist_eq_zero.mp
    have hh := hdist (pick (L x)) x
    rw [hp hx', dist_self] at hh
    exact le_antisymm hh dist_nonneg
  have hR : R ⊆ Icc 0 (L T) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨by simpa [L] using hm hx.1,hm hx.2⟩
  calc
    _ ≤ Measure.hausdorffMeasure 1 (F '' R) := measure_mono hs
    _ ≤ Measure.hausdorffMeasure 1 R := by simpa using hF.hausdorffMeasure_image_le (d := 1) zero_le_one
    _ ≤ Measure.hausdorffMeasure 1 (Icc 0 (L T)) := measure_mono hR
    _ = _ := by rw [hausdorffMeasure_real, Real.volume_Icc, sub_zero]

lemma circle_open {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ ud)
    (hn : ∀ z ∈ ud, deriv φ z ≠ 0) : ∀ s ⊆ ud, IsOpen s → IsOpen (φ '' s) := by
  have ha := hd.analyticOnNhd Metric.isOpen_ball
  rcases ha.is_constant_or_isOpen ((convex_ball (0 : ℂ) 1).isPreconnected) with ⟨c,hc⟩ | hh
  · exfalso
    have h₀ : (0 : ℂ) ∈ ud := by simp
    have he' : ∀ᶠ z : ℂ in nhds 0, z ∈ ud := Metric.isOpen_ball.mem_nhds h₀
    have he : φ =ᶠ[nhds (0 : ℂ)] (fun _ => c) := he'.mono hc
    exact hn 0 h₀ (by rw [he.deriv_eq]; simp)
  · exact hh

lemma curve_front {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ ud)
    (hn : ∀ z ∈ ud, deriv φ z ≠ 0) {r : ℝ} (hr : r < 1) :
    frontier (φ '' Metric.ball 0 r) ⊆ φ '' Metric.sphere 0 r := by
  have hs : Metric.closedBall (0:ℂ) r ⊆ ud := Metric.closedBall_subset_ball hr
  have ho := circle_open hd hn _ (Metric.ball_subset_closedBall.trans hs) Metric.isOpen_ball
  have hc := (isCompact_closedBall (0:ℂ) r).image_of_continuousOn (hd.continuousOn.mono hs)
  intro z hz
  rw [frontier, ho.interior_eq] at hz
  obtain ⟨w,hw,rfl⟩ := (closure_minimal (image_mono Metric.ball_subset_closedBall) hc.isClosed) hz.1
  exact ⟨w, Metric.mem_sphere.2 (le_antisymm (Metric.mem_closedBall.1 hw)
    (not_lt.1 fun h => hz.2 (mem_image_of_mem _ (Metric.mem_ball.2 h)))), rfl⟩

lemma compact_in_radial {φ : ℂ → ℂ} {U K : Set ℂ} (hb : BijOn φ ud U)
    (hd : DifferentiableOn ℂ φ ud) (hn : ∀ z ∈ ud, deriv φ z ≠ 0)
    (hc : IsCompact K) (hK : K ⊆ U) : ∃ r ∈ Ioo (0:ℝ) 1, K ⊆ φ '' Metric.ball 0 r := by
  haveI : Nonempty (Ioo (0:ℝ) 1) := ⟨⟨1/2, by norm_num⟩⟩
  let V := fun r : Ioo (0:ℝ) 1 => φ '' Metric.ball 0 (r:ℝ)
  have hvo (r : Ioo (0:ℝ) 1) : IsOpen (V r) :=
    circle_open hd hn _ (Metric.ball_subset_ball r.2.2.le) Metric.isOpen_ball
  have hvK : K ⊆ ⋃ r, V r := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := hb.surjOn (hK hz)
    have hw' : ‖w‖ < 1 := by simpa using hw
    obtain ⟨r,hr,hr'⟩ := exists_between hw'
    exact mem_iUnion.2 ⟨⟨r, (norm_nonneg w).trans_lt hr, hr'⟩, mem_image_of_mem _ (by simpa using hr)⟩
  obtain ⟨r,hr⟩ := hc.elim_directed_cover V hvo hvK (fun r s =>
    ⟨max r s, image_mono (Metric.ball_subset_ball (le_max_left r s)), image_mono (Metric.ball_subset_ball (le_max_right r s))⟩)
  exact ⟨r,r.2,hr⟩

lemma vertical_projection {V U : Set ℂ} (ho : IsOpen V) (hs : closure V ⊆ U)
    {l x u y : ℝ} (hl : l < x) (hu : x < u) (hx : (⟨x,y⟩ : ℂ) ∈ V)
    (hu' : (⟨u,y⟩ : ℂ) ∉ U) : y ∈ Complex.im '' (frontier V ∩ Complex.re ⁻¹' Ioo l u) := by
  let L := fun s : ℝ => (⟨s,y⟩ : ℂ)
  have hL : Continuous L := by change Continuous (fun s : ℝ => Complex.equivRealProdCLM.symm (s,y)); fun_prop
  let S := Icc x u ∩ L ⁻¹' closure V
  have hc : IsCompact S := isCompact_Icc.inter_right (isClosed_closure.preimage hL)
  have hs' : S.Nonempty := ⟨x, ⟨le_rfl,hu.le⟩, subset_closure hx⟩
  obtain ⟨a,ha,ham⟩ := hc.exists_isMaxOn hs' continuous_id.continuousOn
  have hau : a < u := lt_of_le_of_ne ha.1.2 (fun h => hu' (hs (by simpa [L, h] using ha.2)))
  refine ⟨L a, ⟨?_, (hl.trans_le ha.1.1), hau⟩, rfl⟩
  rw [frontier,ho.interior_eq]
  refine ⟨ha.2,?_⟩
  intro hmem
  have hh := hL.continuousAt (x := a) (ho.mem_nhds hmem)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.1 hh
  obtain ⟨b,hab,hb⟩ := exists_between (lt_min hau (lt_add_of_pos_right a hε))
  have hbb : L b ∈ V := he (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hab)]; linarith [lt_of_lt_of_le hb (min_le_right u (a+ε))])
  exact (not_le_of_gt hab) (ham ⟨⟨ha.1.1.trans hab.le, hb.le.trans (min_le_left _ _)⟩,subset_closure hbb⟩)

lemma circle_param {r : ℝ} (hr : 0 < r) : circleMap 0 r '' Icc 0 (2*Real.pi) = Metric.sphere 0 r := by
  apply subset_antisymm
  · rintro _ ⟨t,ht,rfl⟩
    exact circleMap_mem_sphere 0 hr.le t
  · intro z hz
    have hz' : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hzn : ‖z / (r:ℂ)‖ = 1 := by rw [norm_div, hz', norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
    let c : Circle := ⟨z / (r:ℂ), by change z / (r:ℂ) ∈ Metric.sphere 0 1; simpa [Metric.mem_sphere,dist_zero_right] using hzn⟩
    let θ := (z / (r:ℂ)).arg
    have hθ₁ : -Real.pi < θ := Complex.neg_pi_lt_arg _
    have hθ₂ : θ ≤ Real.pi := Complex.arg_le_pi _
    have he := congrArg (fun w : Circle => (w:ℂ)) (Circle.exp_arg c)
    change (↑(Circle.exp θ) : ℂ) = z / (r:ℂ) at he
    have hθ (x : ℝ) (hx : (↑(Circle.exp x) : ℂ) = z / (r:ℂ)) : circleMap 0 r x = z := by
      simp only [circleMap_zero]
      rw [← Circle.coe_exp, hx, mul_div_cancel₀ _ (ofReal_ne_zero.2 hr.ne')]
    by_cases h : 0 ≤ θ
    · exact ⟨θ,⟨h,by linarith [Real.pi_pos]⟩,hθ θ he⟩
    · have hh := Circle.periodic_exp θ
      exact ⟨θ+2*Real.pi,⟨by linarith [Real.pi_pos],by linarith [lt_of_not_ge h]⟩,hθ _ (by rw [hh]; exact he)⟩

lemma hardy_length {U : Set ℂ} {F : ℂ → ℂ} {p : ℝ} (hU : IsOpen U)
    (hlb : ∀ z ∈ U, 1 ≤ ‖F z‖) (h : HardySmirnov p U F) :
    ∃ φ : ℂ → ℂ, BijOn φ ud U ∧ DifferentiableOn ℂ φ ud ∧
      (∀ w ∈ ud, deriv φ w ≠ 0) ∧ ∃ M : ℝ, ∀ r ∈ Ioo (0:ℝ) 1,
        Measure.hausdorffMeasure 1 (φ '' Metric.sphere 0 r) ≤ ENNReal.ofReal M := by
  obtain ⟨hp,hF,φ,hφ,hd,hn,M,hM⟩ := h
  refine ⟨φ,hφ,hd,hn,(2*Real.pi)*max M 0,?_⟩
  intro r hr
  let c := circleMap 0 r
  let f := φ ∘ c
  let g := fun t : ℝ => ‖F (φ (c t))‖ ^ p * ‖deriv φ (c t)‖
  have hc : Continuous c := continuous_circleMap 0 r
  have hcD (t : ℝ) : c t ∈ ud := by simpa [c,abs_of_pos hr.1] using hr.2
  have hcU (t : ℝ) : φ (c t) ∈ U := hφ.mapsTo (hcD t)
  have hd' (t : ℝ) : DifferentiableAt ℂ φ (c t) := hd.differentiableAt (Metric.isOpen_ball.mem_nhds (hcD t))
  have hdc (t : ℝ) : HasDerivAt c (c t * I) t := by
    have hh := (differentiable_circleMap 0 r t).hasDerivAt
    simpa only [c,deriv_circleMap] using hh
  have hdf (t : ℝ) := (hd' t).hasDerivAt.scomp t (hdc t)
  have hcont : Continuous g := by
    have hfc : Continuous (F ∘ f) := by
      apply continuous_iff_continuousAt.2
      intro t
      have hff : ContinuousAt F (f t) := hF.continuousOn.continuousAt (hU.mem_nhds (hcU t))
      exact hff.comp (show ContinuousAt f t from (hdf t).continuousAt)
    have hdc' : Continuous (deriv φ ∘ c) := continuous_iff_continuousAt.2 fun t =>
      ((hd.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (hcD t))).comp hc.continuousAt
    exact (hfc.norm.rpow_const (fun _ => Or.inr hp.le)).mul hdc'.norm
  have hh := length_bound (T := 2*Real.pi) (fun t => (hdf t).differentiableAt) hcont
    (fun t => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)) ?_
  · rw [← circle_param hr.1, image_image]
    apply hh.trans
    apply ENNReal.ofReal_le_ofReal
    have hMM := hM r hr
    rw [Real.circleAverage_def,smul_eq_mul] at hMM
    change (2*Real.pi)⁻¹ * (∫ t in 0..2*Real.pi, g t) ≤ M at hMM
    have hi := mul_le_mul_of_nonneg_left (hMM.trans (le_max_left M 0)) Real.two_pi_pos.le
    rwa [← mul_assoc,mul_inv_cancel₀ Real.two_pi_pos.ne',one_mul] at hi
  · intro t
    rw [(hdf t).deriv,smul_eq_mul,norm_mul,norm_mul,norm_I,mul_one]
    have hnorm : ‖c t‖ = r := by simp [c,abs_of_pos hr.1]
    rw [hnorm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact hr.2.le.trans (Real.one_le_rpow (hlb _ (hcU t)) hp.le)

lemma rough_obstruction {φ : ℂ → ℂ} {M : ℝ} (hb : BijOn φ ud rough)
    (hd : DifferentiableOn ℂ φ ud) (hn : ∀ z ∈ ud, deriv φ z ≠ 0)
    (hM : ∀ r ∈ Ioo (0:ℝ) 1, Measure.hausdorffMeasure 1 (φ '' Metric.sphere 0 r) ≤ ENNReal.ofReal M) : False := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_atTop.1 heights_diverge) (max M 0 + 1))
  let K := fun n => (fun y : ℝ => (⟨peak n,y⟩ : ℂ)) '' Icc 2 (2+peak n/4)
  have hK (n : ℕ) : IsCompact (K n) := by
    apply isCompact_Icc.image
    change Continuous (fun y : ℝ => Complex.equivRealProdCLM.symm (peak n,y))
    fun_prop
  have hc : IsCompact (⋃ n ∈ Finset.range N, K n) := (Finset.finite_toSet _).isCompact_biUnion (fun n _ => hK n)
  have hKU : (⋃ n ∈ Finset.range N, K n) ⊆ rough := by
    simp only [iUnion_subset_iff]
    intro n hn z hz
    obtain ⟨y,hy,rfl⟩ := hz
    exact rough_column n y hy
  obtain ⟨r,hr,hcov⟩ := compact_in_radial hb hd hn hc hKU
  let V := φ '' Metric.ball 0 r
  have hsub : Metric.closedBall (0:ℂ) r ⊆ ud := Metric.closedBall_subset_ball hr.2
  have ho : IsOpen V := circle_open hd hn _ (Metric.ball_subset_closedBall.trans hsub) Metric.isOpen_ball
  have hs : closure V ⊆ rough := (closure_minimal (image_mono Metric.ball_subset_closedBall)
    ((isCompact_closedBall (0:ℂ) r).image_of_continuousOn (hd.continuousOn.mono hsub)).isClosed).trans
      (fun z ⟨w,hw,he⟩ => he ▸ hb.mapsTo (hsub hw))
  let R := φ '' Metric.sphere 0 r
  let Rn := fun n => frontier V ∩ Complex.re ⁻¹' Ioo (wall (n+1)) (wall n)
  have hdis : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint Rn := by
    intro i hi j hj hij
    exact disjoint_left.2 (fun z hz hz' => disjoint_left.1 (strips_disj hij) hz.2 hz'.2)
  have hm (n : ℕ) : MeasurableSet (Rn n) := isClosed_frontier.measurableSet.inter
    (isOpen_Ioo.preimage Complex.continuous_re).measurableSet
  have him : LipschitzWith 1 Complex.im := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa [Real.dist_eq, dist_eq_norm] using Complex.abs_im_le_norm (a-b)
  have hsmall (n : ℕ) (hn' : n ∈ Finset.range N) : ENNReal.ofReal (peak n/4) ≤ Measure.hausdorffMeasure 1 (Rn n) := by
    have hsub : Icc 2 (2+peak n/4) ⊆ Complex.im '' (Rn n) := by
      intro y hy
      apply vertical_projection ho hs (strip_width n).1 (strip_width n).2 _ (rough_wall n y hy)
      exact hcov (mem_iUnion.2 ⟨n,mem_iUnion.2 ⟨hn',mem_image_of_mem _ hy⟩⟩)
    have ha := measure_mono (μ := Measure.hausdorffMeasure 1) hsub
    rw [hausdorffMeasure_real, Real.volume_Icc, add_sub_cancel_left] at ha
    exact ha.trans (by simpa using him.hausdorffMeasure_image_le (d := 1) zero_le_one (Rn n))
  have hbig : ENNReal.ofReal (∑ n ∈ Finset.range N, peak n/4) ≤ ENNReal.ofReal (max M 0) := calc
    _ = ∑ n ∈ Finset.range N, ENNReal.ofReal (peak n/4) := ENNReal.ofReal_sum_of_nonneg (fun n _ => div_nonneg (peak_pos n).le (by norm_num))
    _ ≤ ∑ n ∈ Finset.range N, Measure.hausdorffMeasure 1 (Rn n) := Finset.sum_le_sum hsmall
    _ = Measure.hausdorffMeasure 1 (⋃ n ∈ Finset.range N, Rn n) := (measure_biUnion_finset hdis (fun n _ => hm n)).symm
    _ ≤ Measure.hausdorffMeasure 1 R := measure_mono (by simp only [iUnion_subset_iff]; exact fun n _ z hz => curve_front hd hn hr.2 hz.1)
    _ ≤ _ := (hM r hr).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hf := (ENNReal.ofReal_le_ofReal_iff (le_max_right M 0)).1 hbig
  linarith [hN N le_rfl]

lemma endpoints_outer : (-1:ℂ) ∈ frontier outer ∧ (1:ℂ) ∈ frontier outer := by
  constructor <;> apply (mem_vertical_frontier _ _ _ _).2 <;> norm_num [cap_endpoint.1,cap_endpoint.2]

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476585.main) := by
  intro h
  have hh := h outer upper ud (-1) 1 arcPath (region_domain outerMap) outer_rect
    endpoints_outer.1 endpoints_outer.2 (by norm_num) arc_inj arc_ana cut_outer
    (region_domain upperMap) disk_domain sides_disjoint split_outer cut_frontiers.1 cut_frontiers.2 arc_side
    (fun _ => (2:ℂ)*(Real.pi:ℂ)*I) continuation continuousOn_const (fun _ hz => continuation_integral hz)
    (fun _ hp hp' => continuation_hardy hp hp') rough rough_sub (region_domain roughMap) (region_jordan roughMap)
    rough_cut rough_off_cut continuation
    (fun z hz => (continuation_diff ⟨((mem_outer z).1 hz).1,((mem_outer z).1 hz).2.1⟩).differentiableWithinAt)
    (fun _ _ => rfl) (1/2) (by norm_num) (by norm_num)
  obtain ⟨φ,hb,hd,hn,M,hM⟩ := hardy_length (region_domain roughMap).1 (fun z hz =>
    (show (1:ℝ) ≤ Real.pi by linarith [Real.pi_gt_three]).trans
      (continuation_lower ((cap_nonneg z.re).trans_lt ((mem_rough z).1 hz).2.2.1))) hh
  exact rough_obstruction hb hd hn hM