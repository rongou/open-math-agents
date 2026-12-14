import OMAStatements.S_mo_374905

open OMA.S_mo_374905 MeasureTheory Set Filter
open scoped Topology ContDiff

namespace OMA.P_mo_374905

noncomputable def heat (t x : ℝ) : ℝ :=
  t ^ (-(1 / 2) : ℝ) * Real.exp (-(x - 2)^2 / (4 * t))

lemma heatX {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (heat t) (-(x - 2) / (2 * t) * heat t x) x := by
  unfold heat
  have h : HasDerivAt (fun y => t ^ (-(1/2) : ℝ) * Real.exp (-(y-2)^2/(4*t))) _ x :=
    (((((hasDerivAt_id x).sub_const 2).pow 2).neg.div_const (4*t)).exp.const_mul _)
  refine h.congr_deriv ?_
  simp only [Pi.neg_apply, Pi.pow_apply, id_eq]
  ring

lemma heatXX {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (deriv (heat t))
      ((-1 / (2 * t) + (x - 2)^2 / (4 * t^2)) * heat t x) x := by
  have h : deriv (heat t) = fun y => -(y - 2) / (2 * t) * heat t y :=
    funext fun y => (heatX ht y).deriv
  rw [h]
  have h' : HasDerivAt (fun y => -(y-2)/(2*t) * heat t y) _ x :=
    (((hasDerivAt_id x).sub_const 2).neg.div_const (2*t)).mul (heatX ht x)
  refine h'.congr_deriv ?_
  simp only [Pi.neg_apply, Pi.pow_apply, id_eq]
  field_simp [ht.ne']
  <;> ring

lemma heatT {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => heat s x)
      ((-1 / (2 * t) + (x - 2)^2 / (4 * t^2)) * heat t x) t := by
  unfold heat
  have h : HasDerivAt (fun s => s ^ (-(1/2) : ℝ) * Real.exp (-(x-2)^2/(4*s))) _ t :=
    ((hasDerivAt_id t).rpow_const (p := (-(1 / 2) : ℝ))
    (Or.inl ht.ne')).mul
    (((hasDerivAt_const t (-(x - 2)^2)).div ((hasDerivAt_id t).const_mul 4)
      (by positivity)).exp)
  refine h.congr_deriv ?_
  simp only [Pi.div_apply, id_eq]
  rw [Real.rpow_sub_one ht.ne']
  field_simp [ht.ne']
  <;> ring

lemma heatLim {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    Tendsto (fun t => heat t x) (𝓝[>] 0) (𝓝 0) := by
  have hx' : x - 2 ≠ 0 := by linarith [hx.2]
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2)
    ((x - 2)^2 / 4) (by positivity)).comp tendsto_inv_nhdsGT_zero).congr ?_
  intro t
  simp only [Function.comp_apply, heat, Real.rpow_neg_eq_inv_rpow]
  congr 2
  ring

lemma intervalWitness :
    ∃ U V : ℝ → ℝ → State, IntervalSolution U ∧ IntervalSolution V ∧ U 1 0 ≠ V 1 0 := by
  refine ⟨fun t x => (heat t x, 0), fun _ _ => 0, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t x ht hx
    exact ⟨(heatT ht x).deriv.trans (heatXX ht x).deriv.symm, by simp⟩
  · intro t x ht hx
    exact ⟨(heatT ht x).differentiableAt, by fun_prop, (heatXX ht x).differentiableAt,
      by simp, (heatX ht x).differentiableAt, by fun_prop⟩
  · intro x hx
    constructor
    · simp [heat, Real.zero_rpow (show (-(1/2) : ℝ) ≠ 0 by norm_num)]
    · exact (heatLim hx).prodMk_nhds tendsto_const_nhds
  · simp [IntervalSolution]
  · simp [heat, ne_of_gt (Real.exp_pos _)]

lemma linearStrict (p : State) : StrictHyperbolic (fderiv ℝ linearFlux p) := by
  have h := ((hasFDerivAt_const (c := (0 : ℝ)) (x := p)).prodMk
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).fderiv
  change fderiv ℝ linearFlux p = _ at h
  rw [h]
  exact ⟨0, 1, zero_lt_one, ⟨(1, 0), by simp, by simp⟩, ⟨(0, 1), by simp, by simp⟩⟩

lemma fluxDeriv (p q : State) :
    fderiv ℝ flux p q = ((p.1^2 + p.2^2) * q.1 + (2*p.1*p.2 + 1) * q.2, 0) := by
  have h₁ := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have h₂ := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have h := ((((h₁.pow 3).const_mul (1/3)).add (h₁.mul (h₂.pow 2))).add h₂).prodMk
    (hasFDerivAt_const (c := (0 : ℝ)) (x := p))
  have he : (fun x : State => ((1/3) * x.1^3 + x.1*x.2^2 + x.2, (0 : ℝ))) = flux := by
    funext x
    unfold flux
    congr 1
    ring
  change HasFDerivAt (fun x : State => (1 / 3 * x.1^3 + x.1*x.2^2 + x.2, (0 : ℝ))) _ p at h
  rw [← he, h.fderiv]
  simp
  <;> ring

lemma fluxStrict (p : State) : StrictHyperbolic (fderiv ℝ flux p) ↔ p ≠ 0 := by
  constructor
  · rintro ⟨a,b,hab,⟨v,hv,ha⟩,⟨w,hw,hb⟩⟩ rfl
    rw [fluxDeriv] at ha hb
    have H (c : ℝ) (z : State) (hz : z ≠ 0)
        (he : (z.2, (0 : ℝ)) = c • z) : c = 0 := by
      by_contra hc
      have h₂ := congrArg Prod.snd he
      change 0 = c * z.2 at h₂
      have hz₂ := (mul_eq_zero.mp h₂.symm).resolve_left hc
      have h₁ := congrArg Prod.fst he
      change z.2 = c * z.1 at h₁
      rw [hz₂] at h₁
      exact hz (Prod.ext ((mul_eq_zero.mp h₁.symm).resolve_left hc) hz₂)
    have ha' := H a v hv (by simpa using ha)
    have hb' := H b w hw (by simpa using hb)
    linarith
  · intro hp
    let a := p.1^2 + p.2^2
    let b := 2*p.1*p.2 + 1
    have ha : 0 < a := by
      rcases p with ⟨x,y⟩
      have h : x ≠ 0 ∨ y ≠ 0 := by by_contra! h; exact hp (Prod.ext h.1 h.2)
      dsimp [a]
      rcases h with h | h <;> positivity
    refine ⟨0, a, ha, ⟨(-b, a), ?_, ?_⟩, ⟨(1, 0), by simp, ?_⟩⟩
    · intro h
      exact ha.ne' (congrArg Prod.snd h)
    · rw [fluxDeriv]
      change (a * -b + b * a, (0 : ℝ)) = (0 * -b, 0 * a)
      congr 1 <;> ring
    · rw [fluxDeriv]
      change (a * 1 + b * 0, (0 : ℝ)) = (a * 1, a * 0)
      simp

lemma initialBound (d : ℝ) (hd : 0 < d) :
    tsupport (initial d) = Icc (-1 : ℝ) 1 ∧
    eVariationOn (initial d) univ ≤ ENNReal.ofReal (2*d) := by
  have hs : Function.support (initial d) = Ioc (-1 : ℝ) 1 := by
    ext x
    by_cases hx : x ∈ Ioc (-1 : ℝ) 1 <;> simp [Function.mem_support, initial, hx, hd.ne']
  refine ⟨by rw [tsupport, hs, closure_Ioc (by norm_num)], ?_⟩
  let f : ℝ → ℝ := fun x => (initial d x).2
  have range (x : ℝ) : 0 ≤ f x ∧ f x ≤ d := by
    by_cases hx : x ∈ Ioc (-1 : ℝ) 1 <;> simp [f, initial, hx, hd.le]
  have mono : MonotoneOn f (Iic 0) := by
    intro x hx y hy hxy
    by_cases h : x ∈ Ioc (-1 : ℝ) 1
    · have hy' : y ∈ Ioc (-1 : ℝ) 1 := ⟨h.1.trans_le hxy, (mem_Iic.mp hy).trans zero_le_one⟩
      simp [f, initial, h, hy']
    · simpa [f, initial, h] using (range y).1
  have anti : MonotoneOn (fun x => -f x) (Ici 0) := by
    intro x hx y hy hxy
    by_cases h : y ∈ Ioc (-1 : ℝ) 1
    · have hx' : x ∈ Ioc (-1 : ℝ) 1 := ⟨by linarith [mem_Ici.mp hx], hxy.trans h.2⟩
      simp [f, initial, h, hx']
    · simpa [f, initial, h] using (range x).1
  have transfer (s : Set ℝ) : eVariationOn (initial d) s = eVariationOn f s := by
    simp [eVariationOn, edist_dist, Prod.dist_eq, f, initial]
  have flip (s : Set ℝ) : eVariationOn f s = eVariationOn (fun x => -f x) s := by
    simp [eVariationOn, edist_dist, Real.dist_eq, neg_sub_neg, abs_sub_comm]
  have bound {g : ℝ → ℝ} {s : Set ℝ} (h : MonotoneOn g s)
      (hr : ∀ x y, g y - g x ≤ d) : eVariationOn g s ≤ ENNReal.ofReal d := by
    rw [eVariationOn.eq_biSup_inter_Icc]
    simp only [mem_ofPred_eq, iSup_le_iff, and_imp, Prod.forall]
    intro x y hx hy _
    rw [h.eVariationOn_eq hx hy]
    exact ENNReal.ofReal_le_ofReal (hr x y)
  rw [← Iic_union_Ici (a := (0 : ℝ)), eVariationOn.union _ isGreatest_Iic isLeast_Ici,
    transfer, transfer, flip (Ici 0), two_mul, ENNReal.ofReal_add hd.le hd.le]
  exact add_le_add (bound mono (fun x y => by linarith [(range x).1, (range y).2]))
    (bound anti (fun x y => by linarith [(range x).2, (range y).1]))

lemma varNorm (u : ℝ → State) (hu : Integrable u) {B : ℝ} (hB : 0 ≤ B)
    (hv : eVariationOn u univ ≤ ENNReal.ofReal B) (x : ℝ) : ‖u x‖ ≤ B := by
  by_contra! h
  have hdist (y : ℝ) : dist (u x) (u y) ≤ B := by
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    rw [← edist_dist]
    exact (eVariationOn.edist_le u (mem_univ x) (mem_univ y)).trans hv
  have hi : Integrable (fun _ : ℝ => ‖u x‖ - B) := hu.mono
    aestronglyMeasurable_const (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr h)]
      have hy := hdist y
      rw [dist_eq_norm] at hy
      linarith [norm_le_insert' (u x) (u y)])
  have := (integrable_const_iff_isFiniteMeasure (sub_ne_zero.mpr h.ne')).mp hi
  exact (ne_of_lt (measure_lt_top volume (univ : Set ℝ))) Real.volume_univ

lemma noSmall (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ d ∈ Ioo (0 : ℝ) ε, ¬ ∃ U : ℝ → ℝ → State, WeakSolution d U ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Integrable (U t) ∧
        eVariationOn (U t) univ ≤ ENNReal.ofReal (C * (2*d)) := by
  let r := min 1 (1 / (16*C))
  have hr : 0 < r := lt_min zero_lt_one (by positivity)
  let φ : ContDiffBump (1 : ℝ) := ⟨r/2, r, by positivity, by linarith⟩
  have hφ : ContDiff ℝ ∞ φ := φ.contDiff
  have hφ' : ContDiff ℝ ∞ (deriv φ) := contDiff_infty_iff_deriv.mp hφ |>.2
  have hdi : Integrable (deriv φ) :=
    hφ'.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport.deriv
  have hi := hdi.norm
  let K := ∫ x, ‖deriv φ x‖
  have hK : 0 ≤ K := integral_nonneg fun _ => norm_nonneg _
  let M := 2*(2*C)^3*(K+1)
  have hM : 0 < M := by positivity
  let d := min (ε/2) (min 1 (1/(4*M)))
  have hd : 0 < d := by dsimp [d]; positivity
  have hd₁ : d ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hdM : d ≤ 1/(4*M) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨d, ⟨hd, (min_le_left _ _).trans_lt (by linarith)⟩, ?_⟩
  rintro ⟨U, ⟨hm, hweak⟩, hU⟩
  let B := C*(2*d)
  have hB : 0 ≤ B := by positivity
  have hn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) : ‖U t x‖ ≤ B :=
    varNorm (U t) (hU t ht).1 hB (hU t ht).2 x
  have hf (x : ℝ) : ‖φ x‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg φ.nonneg]; exact φ.le_one
  have hleft : ‖pairing (fun x => (U 1 x).1) φ‖ ≤ B * (2*r) := by
    unfold pairing
    have he : (fun x => (U 1 x).1 * φ x) = (Metric.ball (1 : ℝ) r).indicator
        (fun x => (U 1 x).1 * φ x) := by
      funext x
      by_cases hx : x ∈ Metric.ball (1 : ℝ) r
      · simp [hx]
      · have hz : φ x = 0 := by
          apply Function.notMem_support.mp
          rwa [φ.support_eq]
        simp [hx, hz]
    conv_lhs => rw [he, integral_indicator Metric.isOpen_ball.measurableSet]
    haveI : IsFiniteMeasure (volume.restrict (Metric.ball (1 : ℝ) r)) :=
      ⟨by
        rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_ball]
        exact ENNReal.ofReal_lt_top⟩
    refine (norm_integral_le_of_norm_le_const (C := B) ?_).trans_eq ?_
    · filter_upwards with x
      rw [norm_mul]
      exact (mul_le_mul (norm_fst_le _ |>.trans (hn 1 (by simp) x)) (hf x)
        (norm_nonneg _) hB).trans_eq (mul_one _)
    · rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter,
        Real.volume_ball, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*r)]
  have hsource : pairing (fun x => (initial d x).2) (deriv φ) = d := by
    have hzero : φ (-1) = 0 := by
      apply Function.notMem_support.mp
      rw [φ.support_eq]
      have h : r ≤ 1 := min_le_left _ _
      change ¬ dist (-1 : ℝ) 1 < r
      norm_num [Real.dist_eq]
      linarith
    have hone : φ 1 = 1 := φ.one_of_mem_closedBall (by simp [φ, show 0 ≤ r/2 by positivity])
    unfold pairing initial
    simp only
    rw [show (fun x => (Ioc (-1 : ℝ) 1).indicator (fun _ => d) x * deriv φ x) =
      (Ioc (-1 : ℝ) 1).indicator (fun x => d * deriv φ x) by
        funext x; by_cases hx : x ∈ Ioc (-1 : ℝ) 1 <;> simp [hx],
      integral_indicator measurableSet_Ioc, integral_const_mul,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_deriv_eq_sub (fun x _ => hφ.differentiable (by simp) x)
        (hdi.intervalIntegrable), hone, hzero]
    ring
  let N := fun t x => (U t x).1^3/3 + (U t x).1*(U t x).2^2
  have ub (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
      ‖(U t x).1‖ ≤ B ∧ ‖(U t x).2‖ ≤ B :=
    ⟨(norm_fst_le _).trans (hn t ht x), (norm_snd_le _).trans (hn t ht x)⟩
  have hN (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) : ‖N t x‖ ≤ 2*B^3 := by
    obtain ⟨hx,hy⟩ := ub t ht x
    calc
      ‖N t x‖ ≤ ‖(U t x).1‖^3 / 3 + ‖(U t x).1‖ * ‖(U t x).2‖^2 := by
        have h := abs_add_le ((U t x).1^3/3) ((U t x).1*(U t x).2^2)
        rw [abs_div, abs_pow, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h
        exact h
      _ ≤ B^3 / 3 + B*B^2 := by gcongr
      _ ≤ _ := by nlinarith
  have herror (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖pairing (N t) (deriv φ)‖ ≤ (2*B^3)*K := by
    unfold pairing
    apply (norm_integral_le_of_norm_le (hi.const_mul (2*B^3)) ?_).trans_eq
      (integral_const_mul _ _)
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hN t ht x) (norm_nonneg _)
  have hsplit (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      pairing (fun x => (flux (U t x)).1) (deriv φ) - d = pairing (N t) (deriv φ) := by
    have ib {g : ℝ → ℝ} {c : ℝ} (hg : AEStronglyMeasurable g volume)
        (hc : ∀ x, ‖g x‖ ≤ c) : Integrable (fun x => g x * deriv φ x) :=
      hdi.bdd_mul hg (Eventually.of_forall hc)
    have hm₂ := (hU t ht).1.aestronglyMeasurable.snd
    have hs : Measurable (U t) := hm.comp (measurable_const.prodMk measurable_id)
    have hmeas : Measurable (N t) := by dsimp [N]; fun_prop
    have iN := ib hmeas.aestronglyMeasurable (hN t ht)
    have hz := (hweak t ht (deriv φ) hφ' φ.hasCompactSupport.deriv).2
    rw [hsource] at hz
    unfold pairing at hz
    change (∫ x, (N t x + (U t x).2) * deriv φ x) - d = ∫ x, N t x * deriv φ x
    simp_rw [add_mul]
    rw [integral_add iN (ib hm₂ fun x => (ub t ht x).2), hz, add_sub_cancel_right]
  let F := fun t => pairing (fun x => (flux (U t x)).1) (deriv φ)
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖F t - d‖ ≤ d/4 := by
    rw [hsplit t ht]
    apply (herror t ht).trans
    have hmd : M*d ≤ 1/4 := by
      have h := (le_div_iff₀ (show 0 < 4*M by positivity)).mp hdM
      nlinarith
    calc
      2*B^3*K ≤ M*d^3 := by
        dsimp [B, M]; nlinarith [mul_nonneg (sq_nonneg (2*C)) (show 0 ≤ 2*C by positivity),
          mul_nonneg (show 0 ≤ 2*(2*C)^3 by positivity) (show 0 ≤ d^3 by positivity)]
      _ = (M*d)*d^2 := by ring
      _ ≤ (1/4 : ℝ)*d := by
        gcongr
        nlinarith [mul_nonneg hd.le (sub_nonneg.mpr hd₁)]
      _ = _ := by ring
  have hFI : IntervalIntegrable F volume 0 1 := by
    have hmeas : Measurable F := by
      have hk : Measurable (fun z : ℝ × ℝ => (flux (U z.1 z.2)).1 * deriv φ z.2) := by
        unfold flux
        fun_prop
      exact hk.stronglyMeasurable.integral_prod_right'.measurable
    apply IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := 2*d))
      hmeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    rw [uIoc_of_le zero_le_one] at ht
    have hb := hbound t (Ioc_subset_Icc_self ht)
    rw [Real.norm_eq_abs] at hb ⊢
    rcases abs_le.mp hb with ⟨h₁,h₂⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlow : 3*d/4 ≤ ∫ t in (0 : ℝ)..1, F t := by
    calc
      _ = ∫ _ in (0 : ℝ)..1, 3*d/4 := by simp
      _ ≤ _ := by
        apply intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hFI
        intro t ht
        have hb := hbound t ht
        rw [Real.norm_eq_abs] at hb
        linarith [(abs_le.mp hb).1]
  have hw := (hweak 1 (by simp) φ hφ φ.hasCompactSupport).1
  rw [hw] at hleft
  have hsmall : B * (2*r) ≤ d/4 := by
    have hh := (le_div_iff₀ (show 0 < 16*C by positivity)).mp
      (min_le_right (1 : ℝ) (1/(16*C)))
    dsimp [B]
    nlinarith [mul_le_mul_of_nonneg_right hh hd.le]
  have hl := le_abs_self (∫ t in (0 : ℝ)..1, F t)
  change |∫ t in (0 : ℝ)..1, F t| ≤ B * (2*r) at hleft
  linarith

end OMA.P_mo_374905

open OMA.P_mo_374905

theorem OMA.solution : type_of% @OMA.S_mo_374905.main := by
  exact ⟨⟨by unfold linearFlux; fun_prop, linearStrict, intervalWitness⟩,
    by unfold flux; fun_prop, fluxStrict, initialBound, noSmall⟩
