import OMAStatements.S_mo_275942

/-!
Integration by parts on compact subintervals converts every change of
exponent into an identity for a single normalized primitive. The two
improper endpoint limits remove the boundary terms. On the vertical
sampling line this identifies the divided transform with the Fourier
transform of an integrable continuous function. Gaussian Fourier inversion
at each point recovers that function; the fundamental theorem for absolutely
continuous real and imaginary parts gives the inverse density.

The Gaussian inversion step uses Mathlib.Analysis.Fourier.Inversion and
Mathlib's formula for the Fourier transform of a Gaussian.
-/
noncomputable section

section
open Filter MeasureTheory Complex Module Real
open scoped Topology FourierTransform RealInnerProductSpace Complex
namespace OMA.S_mo_275942



/-- Gaussian regularization recovers a continuous value even when the Fourier
transform of the input is bounded but fails to be integrable. -/
theorem abel_recovers {f : ℝ → ℂ} (hf : Integrable f) {t : ℝ} (ht : ContinuousAt f t) :
    Tendsto (fun c => abel (𝓕 f) c t) atTop (𝓝 (f t)) := by
  apply (Real.tendsto_integral_gaussian_smul' hf ht).congr'
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c (hc : 0 < c)
  have hk : Integrable (packet c t) :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa) _ _
  have swap := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar continuous_inner hk hf
  rw [abel]
  change _ = ∫ ξ : ℝ, packet c t ξ • (𝓕 f) ξ
  calc _ = ∫ u : ℝ, (𝓕 (packet c t)) u • f u := by
          congr with u
          change _ = (𝓕 (fun ξ : ℝ => Complex.exp (- (c⁻¹ : ℝ) * ‖ξ‖ ^ 2 + 2 * Real.pi * Complex.I * ⟪t, ξ⟫))) u • f u
          rw [fourier_gaussian_innerProductSpace' (by simpa)]
          congr 2 <;> simp <;> ring
    _ = _ := by simpa using! swap

end OMA.S_mo_275942
end

section
open Filter Set Complex MeasureTheory
open scoped Topology
namespace OMA.S_mo_275942



lemma ac_mul {F G : ℝ → ℂ} {a b : ℝ} (hf : ac F a b) (hg : ac G a b) :
    ac (fun t => F t * G t) a b :=
  ⟨(hf.1.fun_mul hg.1).sub (hf.2.fun_mul hg.2),
    (hf.1.fun_mul hg.2).add (hf.2.fun_mul hg.1)⟩

lemma slope_int {F : ℝ → ℂ} {a b : ℝ} (hf : ac F a b) :
    IntervalIntegrable (slope F) volume a b := by
  have r := hf.1.intervalIntegrable_deriv
  have i := hf.2.intervalIntegrable_deriv
  exact ⟨r.1.ofReal.add (i.1.ofReal.mul_const I), r.2.ofReal.add (i.2.ofReal.mul_const I)⟩

lemma slope_integral {F : ℝ → ℂ} {a b : ℝ} (hf : ac F a b) :
    (∫ t in a..b, slope F t) = F b - F a := by
  have hint := slope_int hf
  apply Complex.ext
  · change RCLike.re (∫ t in a..b, slope F t) = _
    rw [← intervalIntegral.intervalIntegral_re hint]
    simpa [slope] using hf.1.integral_deriv_eq_sub
  · change RCLike.im (∫ t in a..b, slope F t) = _
    rw [← intervalIntegral.intervalIntegral_im hint]
    simpa [slope] using hf.2.integral_deriv_eq_sub

lemma slope_of_hasDerivAt {H : ℝ → ℂ} {z : ℂ} {x : ℝ} (hx : HasDerivAt H z x) : slope H x = z := by
  have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hx).deriv
  have hi := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hx).deriv
  change deriv (fun t => (H t).re) x = z.re at hr
  change deriv (fun t => (H t).im) x = z.im at hi
  simp [slope,hr,hi]

end OMA.S_mo_275942
end

section
open Filter Set Complex MeasureTheory
open scoped Topology
namespace OMA.S_mo_275942

lemma smoothK (z : ℂ) : ContDiff ℝ ⊤ (K z) := (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
lemma derivK (z : ℂ) (t : ℝ) : HasDerivAt (K z) (-z * K z t) t := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-z)).cexp
  unfold K
  simpa [mul_comm] using h

lemma tilt_int (w : ℂ) {g : ℝ → ℂ} {a b : ℝ} (h : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t => K w t * g t) volume a b :=
  h.continuousOn_mul (smoothK w).continuous.continuousOn

end OMA.S_mo_275942
end

section
open Complex Set MeasureTheory Filter
open scoped Topology
namespace OMA.S_mo_275942

lemma slope_ae {H : ℝ → ℂ} {a b : ℝ} (h : ac H a b) :
    ∀ᵐ t, t ∈ uIcc a b → HasDerivAt H (slope H t) t := by
  filter_upwards [h.1.ae_differentiableAt, h.2.ae_differentiableAt] with t hr hi ht
  have r := (hr ht).hasDerivAt.ofReal_comp
  have i := (hi ht).hasDerivAt.ofReal_comp
  have eq : (fun y => Complex.ofReal (H y).re) + (fun y => Complex.ofReal (H y).im * I) = H :=
    funext fun y => Complex.re_add_im (H y)
  simpa only [eq, slope] using r.add (i.mul_const I)

lemma tilt_interval {H : ℝ → ℂ} {a b : ℝ} (h : ac H a b) (w : ℂ) :
    (∫ x in a..b, K w x * slope H x) = K w b * H b - K w a * H a +
      w * ∫ x in a..b, K w x * H x := by
  have hk : ac (K w) a b := by
    constructor
    · exact (Complex.reCLM.contDiff.comp ((smoothK w).of_le (by simp) : ContDiff ℝ 1 (K w))).contDiffOn.absolutelyContinuousOnInterval
    · exact (Complex.imCLM.contDiff.comp ((smoothK w).of_le (by simp) : ContDiff ℝ 1 (K w))).contDiffOn.absolutelyContinuousOnInterval
  have hc : ContinuousOn H (uIcc a b) := by
    have hh := h.1.continuousOn
    have hi := h.2.continuousOn
    convert (Complex.continuous_ofReal.comp_continuousOn hh).add
      ((Complex.continuous_ofReal.comp_continuousOn hi).mul (continuousOn_const (c := I))) using 1
    ext x; simp
  have integ : IntervalIntegrable (fun x => K w x * H x) volume a b :=
    ((smoothK w).continuous.continuousOn.mul hc).intervalIntegrable
  have hid := slope_integral (ac_mul hk h)
  have hcalc : (∫ x in a..b, slope (fun y => K w y * H y) x) =
      ∫ x in a..b, (-w) * (K w x * H x) + K w x * slope H x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [slope_ae h] with x hx mem
    have hd := slope_of_hasDerivAt ((derivK w x).mul (hx (uIoc_subset_uIcc mem)))
    change slope (K w * H) x = _
    rw [hd]; ring
  rw [hcalc, intervalIntegral.integral_add (integ.const_mul _) (tilt_int w (slope_int h)),
    intervalIntegral.integral_const_mul] at hid
  linear_combination hid

end OMA.S_mo_275942
end

section
open Filter Set Complex MeasureTheory Real
open scoped Topology FourierTransform RealInnerProductSpace
namespace OMA.S_mo_275942


lemma re_shift (ξ : ℝ) : (shift ξ).re = 1 := by simp [shift]
lemma shift_ne (ξ : ℝ) : shift ξ ≠ 0 := by
  intro h; have := re_shift ξ; rw [h] at this; norm_num at this

lemma damp_int {H : ℝ → ℂ} (hc : Continuous H) {C : ℝ} (hC : ∀ t, ‖H t‖ ≤ C)
    (hz : ∀ t ≤ 0, H t = 0) {w : ℂ} (hw : 0 < w.re) :
    Integrable (fun t => K w t * H t) := by
  have h : IntegrableOn (K w) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (a := -w) (by simpa using hw) 0
  have hprod : IntegrableOn (fun t => K w t * H t) (Ioi 0) :=
    h.mul_bdd hc.aestronglyMeasurable (ae_of_all _ hC)
  apply hprod.integrable_of_forall_notMem_eq_zero
  intro t ht; simp [hz t (le_of_not_gt ht)]

lemma transform_damp {H : ℝ → ℂ} (hz : ∀ t ≤ 0, H t = 0) (ξ : ℝ) :
    (𝓕 (damp H)) ξ = ∫ t in Ioi (0 : ℝ), K (shift ξ) t * H t := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
    simp [hz t (le_of_not_gt ht)]), Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [damp, K, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, shift]
  push_cast; ring_nf

lemma vertical_recovers {H : ℝ → ℂ} (hc : Continuous H) {v : ℂ} (hv : Tendsto H atTop (𝓝 v))
    {C : ℝ} (hC : ∀ t, ‖H t‖ ≤ C) (hz : ∀ t ≤ 0, H t = 0) {F : ℂ → ℂ} (s : ℂ)
    (hlim : ∀ ξ, Tendsto (boundary (shift ξ) H) atTop (𝓝 (F (s + shift ξ)))) :
    (∀ t, Tendsto (fun c => abel (fun ξ => F (s + shift ξ) / shift ξ) c t)
      atTop (𝓝 (damp H t))) ∧
    ∀ c : ℝ, 0 < c → ∀ t : ℝ, Integrable (fun ξ => packet c t ξ * (F (s+shift ξ)/shift ξ)) := by
  have hft : (fun ξ => F (s + shift ξ) / shift ξ) = 𝓕 (damp H) := by
    funext ξ
    have hsmall : Tendsto (K (shift ξ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [K, Complex.norm_exp, re_shift] using Real.tendsto_exp_neg_atTop_nhds_zero
    have hi := intervalIntegral_tendsto_integral_Ioi 0
      (damp_int hc hC hz (w := shift ξ) (by rw [re_shift]; norm_num)).integrableOn
      (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
    have hl := (hsmall.mul hv).add (hi.const_mul (shift ξ))
    have eq := tendsto_nhds_unique (hlim ξ) hl
    rw [div_eq_iff (shift_ne ξ), transform_damp hz]
    simpa [mul_comm] using eq
  have hD := damp_int hc hC hz (w := 1) (by norm_num)
  constructor
  · rw [hft]
    exact fun _ => abel_recovers hD (((smoothK 1).continuous.mul hc).continuousAt)
  · intro c hcp t
    have hpack : Integrable (packet c t) :=
      GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (by simpa) _ _
    have hco : Continuous (𝓕 (damp H)) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hD
    change Integrable (fun ξ => packet c t ξ * (fun y => F (s+shift y)/shift y) ξ)
    rw [hft]
    apply hpack.mul_bdd hco.aestronglyMeasurable
    exact ae_of_all _ fun ξ => VectorFourier.norm_fourierIntegral_le_integral_norm
      𝐞 volume (innerₗ ℝ) (damp H) ξ

end OMA.S_mo_275942
end

section
open Filter Set Complex MeasureTheory
open scoped Topology FourierTransform
namespace OMA.S_mo_275942


lemma K_mul (a b : ℂ) (x : ℝ) : K a x * K b x = K (a+b) x := by
  rw [K, K, K, ← Complex.exp_add]; congr 1; ring

lemma continuous_boundary {H : ℝ → ℂ} (hc : Continuous H) (w : ℂ) : Continuous (boundary w H) := by
  have h := (smoothK w).continuous.mul hc
  exact h.add (continuous_const.mul (intervalIntegral.continuous_primitive (fun a b => h.intervalIntegrable a b) 0))

lemma cut_candidate {H : ℝ → ℂ} {s z : ℂ} {t : ℝ} (hc : Continuous H)
    (h : ac H 1 t) : cut z (inverseCandidate s H) t =
    boundary (z-s) H t - boundary (z-s) H 1 := by
  have eq (x) : K z x * inverseCandidate s H x = K (z-s) x * slope H x := by
    rw [inverseCandidate, ← mul_assoc, K_mul, sub_eq_add_neg]
  have hcont := (smoothK (z-s)).continuous.mul hc
  have adj := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 1) (hcont.intervalIntegrable (μ := volume) 1 t)
  simp only [cut, eq, tilt_interval h, boundary]
  linear_combination (z-s) * adj

lemma recognized {a : ℝ} {s : ℂ} {F : ℂ → ℂ} {H : ℝ → ℂ}
    (hc : Continuous H) (hz : H 0 = 0) (ha : ∀ u v : ℝ, 0 < u → 0 < v → ac H u v)
    (hlim : ∀ z : ℂ, a < z.re → Tendsto (boundary (z-s) H) atTop (𝓝 (F z))) :
    represents a (inverseCandidate s H) F := by
  refine ⟨fun u v hu hv => tilt_int (-s) (slope_int (ha u v hu hv)), fun z hzr => ?_⟩
  let w := z-s
  have eq {t : ℝ} (ht : 0 < t) : cut z (inverseCandidate s H) t = boundary w H t - boundary w H 1 :=
    cut_candidate hc (ha 1 t zero_lt_one ht)
  refine ⟨-boundary w H 1, ?_, ?_⟩
  · have hb := ((continuous_boundary hc w).continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
    have zero : boundary w H 0 = 0 := by simp [boundary,hz]
    apply Tendsto.congr' (f₁ := fun t => boundary w H t - boundary w H 1)
    · filter_upwards [self_mem_nhdsWithin] with t ht using (eq ht).symm
    · simpa [zero] using hb.tendsto.sub_const (boundary w H 1)
  · apply Tendsto.congr' (f₁ := fun t => boundary w H t - boundary w H 1)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using (eq ht).symm
    · simpa [w, sub_eq_add_neg] using (hlim z hzr).sub_const (boundary w H 1)

end OMA.S_mo_275942
end

section
open Complex MeasureTheory Filter Set
open scoped Topology
namespace OMA.S_mo_275942

lemma ac_congr_real {a b : ℝ} {f g : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (he : Set.EqOn f g (uIcc a b)) : AbsolutelyContinuousOnInterval g a b := by
  rw [absolutelyContinuousOnInterval_iff] at hf ⊢
  intro ε hε
  obtain ⟨δ, hp, hδ⟩ := hf ε hε
  refine ⟨δ, hp, fun E hE hlen => ?_⟩
  calc _ = ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) := by
        apply Finset.sum_congr rfl; intro i hi
        rw [he (hE.1 i hi).1, he (hE.1 i hi).2]
    _ < ε := hδ E hE hlen

lemma local_cut {f : ℝ → ℂ} (hf : localPos f) (s : ℂ) (u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    ac (cut s f) u v := by
  let l := min 1 (min u v)
  let r := max 1 (max u v)
  have lpos : 0 < l := lt_min zero_lt_one (lt_min hu hv)
  have rpos : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
  have l1 : l ≤ 1 := min_le_left _ _
  have r1 : 1 ≤ r := le_max_left _ _
  have box : uIcc u v ⊆ uIcc l r := by
    rw [uIcc_of_le (l1.trans r1)]
    exact Set.Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)
  have base : 1 ∈ uIcc l r := by rw [uIcc_of_le (l1.trans r1)]; exact ⟨l1,r1⟩
  let g := fun x => K s x * f x
  have h := tilt_int s (hf l r lpos rpos)
  have hR : IntervalIntegrable (fun x => (g x).re) volume l r := ⟨h.1.re,h.2.re⟩
  have hI : IntervalIntegrable (fun x => (g x).im) volume l r := ⟨h.1.im,h.2.im⟩
  constructor
  · apply ac_congr_real ((hR.absolutelyContinuousOnInterval_intervalIntegral base).mono box)
    intro t ht
    exact intervalIntegral.intervalIntegral_re (tilt_int s (hf 1 t zero_lt_one ((lt_min hu hv).trans_le ht.1)))
  · apply ac_congr_real ((hI.absolutelyContinuousOnInterval_intervalIntegral base).mono box)
    intro t ht
    exact intervalIntegral.intervalIntegral_im (tilt_int s (hf 1 t zero_lt_one ((lt_min hu hv).trans_le ht.1)))

def normalized (s : ℂ) (f : ℝ → ℂ) (l : ℂ) (t : ℝ) : ℂ :=
  if 0 < t then cut s f t - l else 0

lemma normalized_ac {f : ℝ → ℂ} (hf : localPos f) (s l : ℂ) {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) : ac (normalized s f l) u v := by
  have h := local_cut hf s u v hu hv
  have hconst (a : ℝ) : AbsolutelyContinuousOnInterval (fun _ : ℝ => a) u v :=
    (contDiffOn_const : ContDiffOn ℝ 1 _ _).absolutelyContinuousOnInterval
  constructor
  · apply ac_congr_real (h.1.sub (hconst l.re))
    intro t ht; simp [normalized, (lt_min hu hv).trans_le ht.1]
  · apply ac_congr_real (h.2.sub (hconst l.im))
    intro t ht; simp [normalized, (lt_min hu hv).trans_le ht.1]

lemma continuous_normalized {f : ℝ → ℂ} (hf : localPos f) {s l : ℂ}
    (hl : Tendsto (cut s f) (𝓝[>] 0) (𝓝 l)) : Continuous (normalized s f l) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with x hx
    simp [normalized, not_lt.mpr hx.le]
  · apply continuousAt_iff_continuous_left'_right'.mpr
    constructor
    · change Tendsto _ _ _
      simp only [normalized, lt_irrefl, ↓reduceIte]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      change 0 = (if 0 < x then cut s f x - l else 0)
      rw [if_neg (not_lt.mpr (Set.mem_Iio.mp hx).le)]
    · change Tendsto _ _ _
      have h := hl.sub_const l
      apply Tendsto.congr' (f₁ := fun x => cut s f x - l)
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simp [normalized, Set.mem_Ioi.mp hx]
      · simpa [normalized] using h
  · have h := normalized_ac hf s l (u := t/2) (v := 2*t) (by positivity) (by positivity)
    have mem : uIcc (t/2) (2*t) ∈ 𝓝 t := by
      rw [uIcc_of_le (by linarith)]; exact Icc_mem_nhds (by linarith) (by linarith)
    have hR := (h.1.continuousOn.continuousAt mem)
    have hI := (h.2.continuousOn.continuousAt mem)
    convert (Complex.continuous_ofReal.continuousAt.comp hR).add
      ((Complex.continuous_ofReal.continuousAt.comp hI).mul (continuousAt_const (y := I))) using 1
    funext x; exact (Complex.re_add_im _).symm

end OMA.S_mo_275942
end

section
open Filter Set Complex MeasureTheory
open scoped Topology
namespace OMA.S_mo_275942

lemma normalized_slope {f : ℝ → ℂ} (hf : localPos f) (s l : ℂ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x, x ∈ uIcc 1 t → slope (normalized s f l) x = K s x * f x := by
  have hi := tilt_int s (hf 1 t zero_lt_one ht)
  filter_upwards [hi.ae_hasDerivAt_integral] with x hx hmem
  have hxpos := (lt_min zero_lt_one ht).trans_le hmem.1
  have h := (hx hmem 1 left_mem_uIcc).sub_const l
  apply slope_of_hasDerivAt
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hxpos] with y hy
  simp [normalized,hy,cut]

lemma same_cut {f : ℝ → ℂ} (hf : localPos f) (s l z : ℂ) {t : ℝ} (ht : 0 < t) :
    cut z f t = cut z (inverseCandidate s (normalized s f l)) t := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [normalized_slope hf s l ht] with x hx hm
  rw [inverseCandidate, hx (uIoc_subset_uIcc hm), ← mul_assoc, K_mul]
  rw [← mul_assoc, K_mul]
  simp

lemma boundary_limits {a : ℝ} {f : ℝ → ℂ} {F : ℂ → ℂ} (hf : represents a f F)
    {s l : ℂ} (hl : Tendsto (cut s f) (𝓝[>] 0) (𝓝 l)) :
    ∀ z : ℂ, a < z.re → Tendsto (boundary (z-s) (normalized s f l)) atTop (𝓝 (F z)) := by
  intro z hz
  let H := normalized s f l
  let B := boundary (z-s) H
  have hc := continuous_normalized hf.1 hl
  have eq {t : ℝ} (ht : 0 < t) : B t = cut z f t + B 1 := by
    have h := (same_cut hf.1 s l z ht).trans (cut_candidate hc (normalized_ac hf.1 s l zero_lt_one ht))
    change cut z f t = B t - B 1 at h
    exact (eq_sub_iff_add_eq.mp h).symm
  obtain ⟨u, hu, htop⟩ := hf.2 z hz
  have hzero : B 0 = 0 := by simp [B,H,boundary,normalized]
  have lim₀ : Tendsto B (𝓝[>] 0) (𝓝 (u+B 1)) := by
    apply (hu.add_const (B 1)).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx using (eq hx).symm
  have lim₁ : Tendsto B (𝓝[>] 0) (𝓝 (B 0)) := (continuous_boundary hc _).continuousWithinAt
  have plus : u+B 1 = 0 := (tendsto_nhds_unique lim₀ lim₁).trans hzero
  have htop' := htop.add_const (B 1)
  rw [add_assoc, plus, add_zero] at htop'
  apply htop'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx using (eq hx).symm

lemma bound_normalized {H : ℝ → ℂ} (hc : Continuous H) (hz : ∀ t ≤ 0, H t = 0)
    {v : ℂ} (h : Tendsto H atTop (𝓝 v)) : ∃ C : ℝ, ∀ t, ‖H t‖ ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.norm.eventually_lt_const (lt_add_one ‖v‖))
  let M := max N 0
  have hM : 0 ≤ M := le_max_right _ _
  obtain ⟨t, _, ht⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hM) hc.norm.continuousOn
  refine ⟨max (‖v‖+1) ‖H t‖, fun x => ?_⟩
  by_cases h0 : x ≤ 0
  · rw [hz x h0, norm_zero]; exact (norm_nonneg _).trans (le_max_right _ _)
  by_cases hx : x ≤ M
  · exact (ht (show x ∈ Set.Icc 0 M from ⟨(le_of_not_ge h0),hx⟩)).trans (le_max_right _ _)
  · exact (hN x ((le_max_left _ _).trans (le_of_not_ge hx))).le.trans (le_max_left _ _)

end OMA.S_mo_275942
end

section
open Filter Set Complex MeasureTheory
open scoped Topology FourierTransform
namespace OMA.S_mo_275942





lemma recovery_of_rep {a : ℝ} {F : ℂ → ℂ} {f : ℝ → ℂ} (hf : represents a f F) :
    test a F ∧ ∀ t : ℝ, 0 < t → ∀ᵐ x, x ∈ uIcc 1 t →
      inverseCandidate (anchor a) (recovered a F) x = f x := by
  let s := anchor a
  have hs : a < s.re := by simp [s,anchor]
  obtain ⟨l, hl, hu⟩ := hf.2 s hs
  let H := normalized s f l
  have hc : Continuous H := continuous_normalized hf.1 hl
  have hz (t : ℝ) (ht : t ≤ 0) : H t = 0 := by simp [H,normalized,not_lt.mpr ht]
  have hv : Tendsto H atTop (𝓝 (F s)) := by
    have h := hu.sub_const l
    rw [add_sub_cancel_right] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp [H,normalized,hx]
  obtain ⟨C, hC⟩ := bound_normalized hc hz hv
  have hlim := boundary_limits hf hl
  have hfreq (ξ) : Tendsto (boundary (shift ξ) H) atTop (𝓝 (F (s+shift ξ))) := by
    have hh := hlim (s+shift ξ) (by rw [Complex.add_re,re_shift]; linarith)
    simpa [add_sub_cancel_left] using hh
  have hAbel := vertical_recovers hc hv hC hz s hfreq
  have eq : recovered a F = H := by
    funext t
    change K (-1) t * limUnder atTop (fun c => abel (fun ξ => F (s+shift ξ) / shift ξ) c t) = _
    rw [(hAbel.1 t).limUnder_eq, damp, ← mul_assoc, K_mul, neg_add_cancel]
    simp [K]
  constructor
  · unfold test
    rw [eq]
    exact ⟨hAbel.1,hc,hz,fun _ _ hu hv => normalized_ac hf.1 _ _ hu hv,hlim,hAbel.2⟩
  · intro t ht
    rw [eq]
    filter_upwards [normalized_slope hf.1 s l ht] with x hx hm
    rw [inverseCandidate, hx hm, ← mul_assoc, K_mul, neg_add_cancel]
    simp [K]

theorem complete (a : ℝ) (F : ℂ → ℂ) :
    ((∃ f : ℝ → ℂ, represents a f F) ↔ test a F) ∧
    (test a F → represents a (inverseCandidate (anchor a) (recovered a F)) F) ∧
    (∀ f : ℝ → ℂ, represents a f F → ∀ t : ℝ, 0 < t → ∀ᵐ x,
      x ∈ uIcc 1 t → inverseCandidate (anchor a) (recovered a F) x = f x) := by
  have h (hF : test a F) := recognized hF.2.1 (hF.2.2.1 0 le_rfl) hF.2.2.2.1 hF.2.2.2.2.1
  exact ⟨⟨fun ⟨_,hf⟩ => (recovery_of_rep hf).1, fun hF => ⟨_,h hF⟩⟩, h,
    fun _ hf => (recovery_of_rep hf).2⟩

end OMA.S_mo_275942
end

theorem OMA.solution : type_of% @OMA.S_mo_275942.main := OMA.S_mo_275942.complete
