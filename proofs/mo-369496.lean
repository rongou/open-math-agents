import OMAStatements.S_mo_369496

open Set Complex Filter Metric InnerProductSpace
open scoped Manifold ContDiff Topology Interval
open OMA.S_mo_369496

namespace OMA_Helpers

private theorem boundary (z : ClosedHalfPlane) : halfPlaneModel.IsBoundaryPoint z ↔ height z = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff, extChartAt_self_apply]
  have hr : range halfPlaneModel = im ⁻¹' Ici 0 := by
    ext w
    exact ⟨fun ⟨v, hv⟩ => hv ▸ v.property, fun hw => ⟨⟨w, hw⟩, rfl⟩⟩
  have ho : IsOpenMap im := imCLM.isOpenMap fun y => ⟨⟨0, y⟩, rfl⟩
  rw [hr, frontier, (isClosed_Ici.preimage continuous_im).closure_eq,
    ← ho.preimage_interior_eq_interior_preimage continuous_im, interior_Ici]
  change (0 ≤ height z ∧ ¬ 0 < height z) ↔ _
  constructor
  · intro h
    linarith [h.1, le_of_not_gt h.2]
  · rintro h
    simp [h]

private theorem collapse_eq (z : ℂ) :
    collapse z = z + (((‖z - 1‖ - ‖z + 1‖) / 2 : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [collapse, Complex.norm_def, normSq_apply, sub_re, add_re, sub_im, add_im, ← pow_two]

private theorem continuous_collapse : Continuous collapse := by
  change Continuous (fun z => collapse z)
  simp only [collapse_eq]
  fun_prop

private theorem smooth_collapse (z : ℂ) (hz : 0 < z.im) : ContDiffAt ℝ ∞ collapse z := by
  have hn (a : ℂ) (ha : a.im = 0) : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w - a‖) z :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ (by
      intro h
      have hi := congrArg Complex.im h
      simp [ha, hz.ne'] at hi)
  have hn' : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w + 1‖) z := by
    simpa [sub_neg_eq_add] using hn (-1) (by simp)
  change ContDiffAt ℝ ∞ (fun w => collapse w) z
  simp only [collapse_eq]
  exact contDiffAt_id.add (ofRealCLM.contDiff.contDiffAt.comp z
    (((hn 1 (by simp)).sub hn').div_const 2))

private theorem slice_deriv (y x : ℝ) (hy : 0 < y) :
    ∃ d > 0, HasDerivAt (fun t : ℝ => (collapse ⟨t, y⟩).re) d x := by
  have hs (a : ℝ) :
      HasDerivAt (fun t : ℝ => Real.sqrt ((t - a)^2 + y^2))
        ((x - a) / Real.sqrt ((x - a)^2 + y^2)) x := by
    have h := ((((hasDerivAt_id x).sub_const a).pow 2).add_const (y^2)).sqrt
      (show (x - a)^2 + y^2 ≠ 0 by positivity)
    have h' : (x - a) / Real.sqrt ((x - a)^2 + y^2) =
        2 * (x - a) / (2 * Real.sqrt ((x - a)^2 + y^2)) := by
      field_simp [Real.sqrt_ne_zero'.2 (by positivity : 0 < (x - a)^2 + y^2)]
    simpa [id, Pi.pow_apply, ← h'] using h
  have hb (a : ℝ) :
      |(x - a) / Real.sqrt ((x - a)^2 + y^2)| < 1 := by
    have hp : 0 < Real.sqrt ((x - a)^2 + y^2) := by positivity
    rw [abs_div, abs_of_pos hp, div_lt_one hp]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (x - a)^2 + y^2), sq_abs (x - a),
      sq_pos_of_pos hy, abs_nonneg (x - a)]
  have h := (hasDerivAt_id x).add (((hs 1).sub (hs (-1))).div_const 2)
  have hp := (abs_lt.mp (hb (-1))).2
  rw [sub_neg_eq_add] at hp
  simp only [sub_neg_eq_add] at h
  refine ⟨_, ?_, h⟩
  linarith [(abs_lt.mp (hb 1)).1, hp]

private theorem slice_surj (y : ℝ) : Function.Surjective fun x : ℝ => (collapse ⟨x, y⟩).re := by
  let f (x : ℝ) := (collapse ⟨x, y⟩).re
  have hb (x : ℝ) : |f x - x| ≤ 1 := by
    let z : ℂ := ⟨x, y⟩
    have h := abs_norm_sub_norm_le (z - 1) (z + 1)
    rw [show z - 1 - (z + 1) = -(2 : ℂ) by ring, norm_neg, norm_ofNat] at h
    change |(collapse z).re - z.re| ≤ 1
    rw [collapse_eq, add_re, ofReal_re, add_sub_cancel_left, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  intro x
  have hf : Continuous f := continuous_re.comp (continuous_collapse.comp
    (equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)))
  have h := intermediate_value_univ (x - 1) (x + 1) hf
  suffices x ∈ range f by
    exact this
  apply h
  exact ⟨by linarith [(abs_le.mp (hb (x - 1))).2],
    by linarith [(abs_le.mp (hb (x + 1))).1]⟩

private theorem inj_deriv (z : ℂ) (hz : 0 < z.im) :
    Function.Injective (fderiv ℝ collapse z) := by
  let D := fderiv ℝ collapse z
  have hd : HasFDerivAt collapse D z :=
    ((smooth_collapse z hz).differentiableAt (by simp)).hasFDerivAt
  have hi : imCLM.comp D = imCLM :=
    (imCLM.hasFDerivAt.comp z hd).unique imCLM.hasFDerivAt
  obtain ⟨d, hdp, hslice⟩ := slice_deriv z.im z.re hz
  have hl : HasDerivAt (fun t : ℝ => (t : ℂ) + (z.im : ℂ) * I) 1 z.re := by
    simpa using (ofRealCLM.hasFDerivAt.hasDerivAt (x := z.re)).add_const ((z.im : ℂ) * I)
  have hd' : HasDerivAt (fun t : ℝ => (collapse ⟨t, z.im⟩).re) ((D 1).re) z.re := by
    have hh := (reCLM.hasFDerivAt.comp z hd)
    rw [← re_add_im z] at hh
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, reCLM_apply,
      ← Complex.mk_eq_add_mul_I] using hh.comp_hasDerivAt z.re hl
  rw [injective_iff_map_eq_zero D]
  intro v hv
  have hvi : v.im = 0 := by
    simpa [D, hv] using (DFunLike.congr_fun hi v).symm
  have hvr : v.re • (1 : ℂ) = v := by
    apply Complex.ext <;> simp [hvi]
  have hh := congrArg Complex.re (show D (v.re • 1) = 0 by rw [hvr, hv])
  rw [map_smul, smul_re, smul_eq_mul, zero_re] at hh
  rw [hd'.unique hslice] at hh
  exact Complex.ext ((mul_eq_zero.mp hh).resolve_right hdp.ne') hvi

private theorem conservative_strip {g : ℂ → ℂ} {a b : ℝ}
    (hc : Continuous g) (hd : DifferentiableOn ℂ g interiorHalfPlane)
    (hzero : ∀ z : ℂ, z.re ∈ Ioo a b → z.im ≤ 0 → g z = 0) :
    IsConservativeOn g (re ⁻¹' Ioo a b) := by
  intro z w hzw
  have hz : z.re ∈ Ioo a b := hzw ⟨left_mem_uIcc, left_mem_uIcc⟩
  have hw : w.re ∈ Ioo a b := hzw ⟨right_mem_uIcc, right_mem_uIcc⟩
  have hH (y : ℝ) : (∫ x in z.re..w.re, g (⟨x, y⟩ : ℂ)) =
      ∫ x in z.re..w.re, g (⟨x, max y 0⟩ : ℂ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rcases le_total 0 y with hy | hy
    · rw [max_eq_left hy]
    · have hxab : x ∈ Ioo a b := ordConnected_Ioo.uIcc_subset hz hw hx
      rw [max_eq_right hy, hzero ⟨x, y⟩ hxab hy, hzero ⟨x, 0⟩ hxab le_rfl]
  have hV (x : ℝ) (hx : x ∈ Ioo a b) (s t : ℝ) :
      (∫ y in s..t, g (⟨x, y⟩ : ℂ)) = ∫ y in max s 0..max t 0, g (⟨x, y⟩ : ℂ) := by
    let f (y : ℝ) := g (⟨x, y⟩ : ℂ)
    have hf : Continuous f := hc.comp
      (equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id))
    have he (y : ℝ) : (∫ v in y..max y 0, f v) = 0 := by
      rcases le_total 0 y with h | h
      · simp [max_eq_left h]
      · rw [max_eq_right h]
        calc
          _ = ∫ _ in y..0, (0 : ℂ) := by
            apply intervalIntegral.integral_congr
            intro v hv
            rw [uIcc_of_le h] at hv
            exact hzero ⟨x, v⟩ hx hv.2
          _ = _ := intervalIntegral.integral_zero
    have hint := hf.intervalIntegrable (μ := MeasureTheory.volume)
    have h₁ := intervalIntegral.integral_add_adjacent_intervals (hint s (max s 0)) (hint (max s 0) (max t 0))
    have h₂ := intervalIntegral.integral_add_adjacent_intervals (hint s t) (hint t (max t 0))
    rw [he s, zero_add] at h₁
    rw [he t, add_zero] at h₂
    exact h₂.trans h₁.symm
  have hC := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn g
    ⟨z.re, max z.im 0⟩ ⟨w.re, max w.im 0⟩ hc.continuousOn
    (hd.mono (by intro u hu; exact lt_of_le_of_lt (by positivity) hu.2.1))
  simp only [eq_neg_iff_add_eq_zero, wedgeIntegral_add_wedgeIntegral_eq, ← Complex.mk_eq_add_mul_I]
  rw [hH z.im, hH w.im, hV w.re hw, hV z.re hz]
  simpa only [← Complex.mk_eq_add_mul_I] using hC

private theorem no_extension :
    ¬ (∃ e : ClosedHalfPlane ≃ₜ ClosedHalfPlane,
      (∀ z : ClosedHalfPlane, 0 < height z ↔ 0 < height (e z)) ∧
      DifferentiableOn ℂ (inverseInCoordinates e) interiorHalfPlane) := by
  rintro ⟨e, he, hd⟩
  let g (z : ℂ) := collapse (e.symm (halfPlaneModel.symm z)).val
  have hc : Continuous g := continuous_collapse.comp
    (continuous_subtype_val.comp (e.symm.continuous.comp halfPlaneModel.continuous_symm))
  have hg (z : ℂ) : (g z).im = (e.symm (halfPlaneModel.symm z)).val.im := rfl
  have hpos (z : ℂ) (hz : 0 < z.im) : 0 < (g z).im := by
    rw [hg]
    apply (he (e.symm (halfPlaneModel.symm z))).mpr
    rw [e.apply_symm_apply]
    change 0 < max z.im 0
    positivity
  have hdiff : DifferentiableOn ℂ g interiorHalfPlane := hd.congr fun z hz => by
    have hz' : 0 ≤ z.im := le_of_lt hz
    have hh : halfPlaneModel.symm z = ⟨z, hz'⟩ := Subtype.ext (Complex.ext rfl (max_eq_left hz'))
    simp [g, hh, inverseInCoordinates, hz']
  let zero : ClosedHalfPlane := ⟨0, by simp⟩
  let p : ℂ := (e zero).val
  have hp : p.im = 0 := le_antisymm (le_of_not_gt (fun h => by
    have h' := (he zero).mpr h
    simp [zero, height] at h')) (e zero).property
  let q (x : ℝ) : ClosedHalfPlane := e.symm ⟨(x : ℂ), by simp⟩
  have hq : q p.re = zero := by
    have h : (⟨(p.re : ℂ), by simp⟩ : ClosedHalfPlane) = e zero :=
      Subtype.ext (Complex.ext (by simp [p]) (by simpa only [ofReal_im] using hp.symm))
    exact (congrArg e.symm h).trans (e.symm_apply_apply zero)
  have hnear : (fun x => (q x).val.re) ⁻¹' Ioo (-1) 1 ∈ 𝓝 p.re := by
    apply IsOpen.mem_nhds (isOpen_Ioo.preimage (continuous_re.comp (continuous_subtype_val.comp
      (e.symm.continuous.comp (continuous_ofReal.subtype_mk _)))))
    change (q p.re).val.re ∈ Ioo (-1) 1
    rw [hq]
    norm_num [zero]
  obtain ⟨a, b, hab, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnear
  have hzero (z : ℂ) (hz : z.re ∈ Ioo a b) (hi : z.im ≤ 0) : g z = 0 := by
    have hh : halfPlaneModel.symm z = (⟨(z.re : ℂ), by simp⟩ : ClosedHalfPlane) :=
      Subtype.ext (Complex.ext rfl (max_eq_right hi))
    have hj : (q z.re).val.im = 0 := le_antisymm (le_of_not_gt (fun hp' => by
      have h := (he (q z.re)).mp hp'
      simp [q, height] at h)) (q z.re).property
    have hx : (q z.re).val.re ∈ Ioo (-1 : ℝ) 1 := hs hz
    change collapse (e.symm (halfPlaneModel.symm z)).val = 0
    rw [hh]
    change collapse (q z.re).val = 0
    apply Complex.ext
    · simp [collapse, hj, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.mpr hx.2.le),
        abs_of_nonneg (by linarith [hx.1] : 0 ≤ (q z.re).val.re + 1)]
      ring
    · exact hj
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.preimage continuous_re) p hab
  have ha : AnalyticOnNhd ℂ g (ball p r) :=
    (((conservative_strip hc hdiff hzero).mono hball).isExactOn_ball hc.continuousOn).differentiableOn
      isOpen_ball |>.analyticOnNhd isOpen_ball
  have hm (t : ℝ) (ht : |t| < r) : p + (t : ℂ) * I ∈ ball p r := by
    rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs]
  let l := p + ((-(r / 2) : ℝ) : ℂ) * I
  let u := p + ((r / 2 : ℝ) : ℂ) * I
  have hl : l ∈ ball p r := hm _ (by rw [abs_of_nonpos (by linarith)]; linarith)
  have hu : u ∈ ball p r := hm _ (by rw [abs_of_pos (by linarith)]; linarith)
  have hli : l.im < 0 := by simp [l, mul_im, hp]; linarith
  have hui : 0 < u.im := by simp [u, mul_im, hp]; linarith
  have heq : g =ᶠ[𝓝 l] fun _ => 0 := by
    have hmem : {z : ℂ | z.im < 0} ∈ 𝓝 l :=
      (isOpen_lt continuous_im continuous_const).mem_nhds hli
    filter_upwards [isOpen_ball.mem_nhds hl, hmem] with z hz hzi
    exact hzero z (hball hz) (le_of_lt hzi)
  have hz := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball p r).isPreconnected hl heq hu
  simpa [hz] using hpos u hui

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_369496.main := by
  classical
  let : ContractibleSpace ClosedHalfPlane :=
    (convex_halfSpace_im_ge 0).contractibleSpace ⟨0, by simp⟩
  let zero : ClosedHalfPlane := ⟨0, by simp⟩
  refine ⟨inferInstance, inferInstance, imCLM.contDiff.contMDiff.comp halfPlaneModel.contMDiff,
    fun z _ => (analyticAt_id (𝕜 := ℂ) (z := z)).harmonicAt.comp_CLM imCLM,
    ⟨zero, (boundary zero).2 rfl⟩, ?_, ?_, continuous_collapse, ?_, ?_,
    fun z hz => (smooth_collapse z hz).contDiffWithinAt, inj_deriv, fun z => rfl, ?_⟩
  · let f : ℝ → ClosedHalfPlane := fun x => ⟨(x : ℂ), by simp⟩
    have hf : Continuous f := continuous_ofReal.subtype_mk _
    have he : {z : ClosedHalfPlane | halfPlaneModel.IsBoundaryPoint z} = range f := by
      ext z
      rw [mem_ofPred_eq, boundary]
      constructor
      · intro hz
        exact ⟨z.val.re, Subtype.ext (Complex.ext (by simp [f]) (by simpa [f, height] using hz.symm))⟩
      · rintro ⟨x, rfl⟩
        simp [height, f]
    rw [he, ← image_univ]
    exact isConnected_univ.image f hf.continuousOn
  · exact fun z => ⟨(boundary z).1, fun h => lt_of_le_of_ne z.property (Ne.symm (h ∘ (boundary z).2))⟩
  · intro z hz
    obtain ⟨x, hx⟩ := slice_surj z.im z.re
    exact ⟨⟨x, z.im⟩, hz, Complex.ext hx rfl⟩
  · refine ⟨fun z hz => hz, ?_, ?_⟩
    · intro a ha b hb hab
      have hi := congrArg Complex.im hab
      have hy : a.im = b.im := hi
      have hm : StrictMono fun x : ℝ => (collapse ⟨x, a.im⟩).re :=
        strictMono_of_deriv_pos fun x => by
          obtain ⟨d, hp, hd⟩ := slice_deriv a.im x ha
          rwa [hd.deriv]
      apply Complex.ext (hm.injective ?_) hy
      have h := congrArg Complex.re hab
      change (collapse ⟨a.re, a.im⟩).re = (collapse ⟨b.re, b.im⟩).re at h
      rwa [← hy] at h
    · intro z hz
      obtain ⟨x, hx⟩ := slice_surj z.im z.re
      exact ⟨⟨x, z.im⟩, hz, Complex.ext hx rfl⟩
  · exact no_extension
