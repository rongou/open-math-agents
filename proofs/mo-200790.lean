import OMAStatements.S_mo_200790

open Set MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

namespace OMA.S_mo_200790

private def gap (z : ℂ) : ℝ := 1 - ‖z‖ ^ 2
private def height (z : ℂ) : ℝ := (gap z)⁻¹
private def potential (z : ℂ) : ℝ := height z - Real.sin (height z)

-- The potential goes to infinity, while the factor is small on a sequence of entire circles.
private def weight (z : ℂ) : ℝ :=
  gap z + 2 * (height z) ^ 2 * (1 - Real.cos (height z))

private lemma norm_lt {z : ℂ} (hz : z ∈ disk) : ‖z‖ < 1 := by
  simpa [disk, Complex.dist_eq] using hz

private lemma mem_disk {z : ℂ} (hz : ‖z‖ < 1) : z ∈ disk := by
  simpa [disk, Complex.dist_eq] using hz

private lemma gap_pos {z : ℂ} (hz : z ∈ disk) : 0 < gap z := by
  unfold gap
  nlinarith [norm_lt hz, norm_nonneg z]

private lemma gap_smooth : ContDiff ℝ ∞ gap := by
  exact contDiff_const.sub (contDiff_norm_sq ℝ)

private lemma height_smooth : ContDiffOn ℝ ∞ height disk := by
  exact gap_smooth.contDiffOn.inv (fun z hz => (gap_pos hz).ne')

private lemma potential_smooth : ContDiffOn ℝ ∞ potential disk :=
  height_smooth.sub (Real.contDiff_sin.contDiffOn.comp height_smooth (mapsTo_univ _ _))

private lemma weight_smooth : ContDiffOn ℝ ∞ weight disk := by
  have hc : ContDiffOn ℝ ∞ (fun z => Real.cos (height z)) disk :=
    Real.contDiff_cos.contDiffOn.comp height_smooth (mapsTo_univ _ _)
  exact gap_smooth.contDiffOn.add
    ((contDiffOn_const.mul (height_smooth.pow 2)).mul (contDiffOn_const.sub hc))

private lemma weight_pos {z : ℂ} (hz : z ∈ disk) : 0 < weight z := by
  unfold weight
  exact add_pos_of_pos_of_nonneg (gap_pos hz)
    (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _)))

private lemma length_eq {x y : Disk} (c : SmoothPath x y) :
    pathLength weight c = ∫ t in (0 : ℝ)..1, weight (c.curve t) *
      ‖derivWithin c.curve (Icc 0 1) t‖ := by
  unfold pathLength
  apply intervalIntegral.integral_congr
  intro t ht
  have hw := (weight_pos (c.inside (by simpa [uIcc_of_le zero_le_one] using ht))).le
  simp [tensor, ← mul_pow, Real.sqrt_sq, mul_nonneg hw (norm_nonneg _)]

private lemma interval_unique : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) :=
  uniqueDiffOn_Icc zero_lt_one

private lemma speed_cont {x y : Disk} (c : SmoothPath x y) :
    ContinuousOn (derivWithin c.curve (Icc 0 1)) (Icc 0 1) :=
  c.smooth.continuousOn_derivWithin interval_unique le_rfl

private def potentialSpeed (z v : ℂ) : ℝ :=
  (2 * height z ^ 2 * (1 - Real.cos (height z))) * ⟪z, v⟫_ℝ

private lemma potential_deriv {x y : Disk} (c : SmoothPath x y) {t : ℝ}
    (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (fun s => potential (c.curve s))
      (potentialSpeed (c.curve t) (derivWithin c.curve (Icc 0 1) t)) (Icc 0 1) t := by
  have hv := ((c.smooth.differentiableOn one_ne_zero) t ht).hasDerivWithinAt
  have hq := hv.norm_sq.const_sub (1 : ℝ)
  have hi := hq.inv (show gap (c.curve t) ≠ 0 from (gap_pos (c.inside ht)).ne')
  convert! hi.sub hi.sin using 1
  unfold potentialSpeed height gap
  simp only [div_eq_mul_inv, inv_pow, Pi.inv_apply]
  ring

private lemma potentialSpeed_le {z : ℂ} (hz : z ∈ disk) (v : ℂ) :
    potentialSpeed z v ≤ weight z * ‖v‖ := by
  let a := 2 * height z ^ 2 * (1 - Real.cos (height z))
  have ha : 0 ≤ a := mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))
  have hinner : ⟪z, v⟫_ℝ ≤ ‖v‖ := by
    calc
      _ ≤ ‖z‖ * ‖v‖ := real_inner_le_norm _ _
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (norm_lt hz).le (norm_nonneg _)
      _ = _ := one_mul _
  calc
    potentialSpeed z v = a * ⟪z, v⟫_ℝ := rfl
    _ ≤ a * ‖v‖ := mul_le_mul_of_nonneg_left hinner ha
    _ ≤ weight z * ‖v‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (gap_pos hz).le) (norm_nonneg _)

private lemma potential_le_length {x y : Disk} (c : SmoothPath x y) :
    potential y - potential x ≤ pathLength weight c := by
  let v := derivWithin c.curve (Icc 0 1)
  have hv : ContinuousOn v (Icc 0 1) := speed_cont c
  have hc := c.smooth.continuousOn
  have hh := height_smooth.continuousOn.comp hc c.inside
  have hps : ContinuousOn (fun t => potentialSpeed (c.curve t) (v t)) (Icc 0 1) := by
    unfold potentialSpeed
    exact ((continuousOn_const.mul (hh.pow 2)).mul
      (continuousOn_const.sub (Real.continuous_cos.comp_continuousOn hh))).mul (hc.inner hv)
  have hws : ContinuousOn (fun t => weight (c.curve t) * ‖v t‖) (Icc 0 1) :=
    (weight_smooth.continuousOn.comp hc c.inside).mul hv.norm
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (potential_smooth.continuousOn.comp hc c.inside)
    (fun t (ht : t ∈ Ioo 0 1) =>
      (potential_deriv c (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (hps.intervalIntegrable_of_Icc zero_le_one)
  simp only [Function.comp_apply, c.start, c.finish] at hFTC
  rw [length_eq, ← hFTC]
  exact intervalIntegral.integral_mono_on zero_le_one
    (hps.intervalIntegrable_of_Icc zero_le_one) (hws.intervalIntegrable_of_Icc zero_le_one)
    (fun t ht => potentialSpeed_le (c.inside ht) (v t))

private lemma potential_le_gdist (x y : Disk) :
    ENNReal.ofReal (potential y - potential x) ≤ gdist weight x y :=
  le_iInf (fun c => ENNReal.ofReal_le_ofReal (potential_le_length c))

private def realPoint (r : ℝ) (hr : |r| < 1) : Disk :=
  ⟨(r : ℂ), mem_disk (by simpa using hr)⟩

private lemma norm_realPoint (r : ℝ) (hr : |r| < 1) :
    ‖(realPoint r hr : ℂ)‖ = |r| := by simp [realPoint]

private lemma arg_circle (z : ℂ) {r : ℝ} (hz : ‖z‖ = r) :
    circleMap 0 r z.arg = z := by
  rw [← hz, circleMap_zero]
  exact Complex.norm_mul_exp_arg_mul_I z

private lemma circle_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) {a : ℝ}
    (hw : ∀ z : ℂ, ‖z‖ = r → weight z = a) (ha : 0 ≤ a)
    {x y : Disk} (hx : ‖(x : ℂ)‖ = r) (hy : ‖(y : ℂ)‖ = r) :
    gdist weight x y ≤ ENNReal.ofReal (a * (2 * Real.pi)) := by
  let α := (x : ℂ).arg
  let β := (y : ℂ).arg
  let θ := fun t : ℝ => α + (β - α) * t
  let γ := fun t : ℝ => circleMap 0 r (θ t)
  have hθ : ContDiff ℝ 1 θ := by dsimp [θ]; fun_prop
  have hγ : ContDiff ℝ 1 γ := (contDiff_circleMap 0 r).comp hθ
  have hn (t : ℝ) : ‖γ t‖ = r := by
    simp [γ, norm_circleMap_zero, abs_of_nonneg hr]
  let c : SmoothPath x y := ⟨γ, hγ.contDiffOn, fun t _ => mem_disk ((hn t).trans_lt hr'),
    by simpa [γ, θ] using arg_circle x hx, by simpa [γ, θ] using arg_circle y hy⟩
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖derivWithin γ (Icc 0 1) t‖ = |β - α| * r := by
    have hθ' : HasDerivAt θ (β - α) t := by
      simpa [θ] using ((hasDerivAt_id t).const_mul (β - α)).const_add α
    have hγ' : HasDerivAt γ ((β - α) • (circleMap 0 r (θ t) * Complex.I)) t :=
      (hasDerivAt_circleMap 0 r (θ t)).scomp t hθ'
    rw [hγ'.hasDerivWithinAt.derivWithin (interval_unique t ht)]
    rw [norm_smul, Real.norm_eq_abs, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one, abs_of_nonneg hr]
  have harg : |β - α| ≤ 2 * Real.pi := by
    have hb := abs_le.mp (Complex.abs_arg_le_pi (y : ℂ))
    have ha' := abs_le.mp (Complex.abs_arg_le_pi (x : ℂ))
    exact abs_le.mpr ⟨by dsimp [α, β]; linarith, by dsimp [α, β]; linarith⟩
  have hconst : Continuous (fun _ : ℝ => a * (2 * Real.pi)) := continuous_const
  have hcont := (weight_smooth.continuousOn.comp c.smooth.continuousOn c.inside).mul (speed_cont c).norm
  apply (iInf_le _ c).trans
  apply ENNReal.ofReal_le_ofReal
  rw [length_eq]
  calc
    _ ≤ ∫ _ in (0 : ℝ)..1, a * (2 * Real.pi) := by
      apply intervalIntegral.integral_mono_on zero_le_one
        (hcont.intervalIntegrable_of_Icc zero_le_one) (hconst.intervalIntegrable 0 1)
      intro t ht
      change weight (γ t) * ‖derivWithin γ (Icc 0 1) t‖ ≤ _
      rw [hw _ (hn t), hd t ht]
      apply mul_le_mul_of_nonneg_left _ ha
      calc
        |β - α| * r ≤ |β - α| * 1 :=
          mul_le_mul_of_nonneg_left hr'.le (abs_nonneg _)
        _ ≤ _ := by simpa using harg
    _ = _ := by simp

private lemma large_circle (b M : ℝ) (hb : 0 ≤ b) (hb' : b < 1) :
    ∃ r T : ℝ, b < r ∧ r < 1 ∧ M < T ∧ 1 < T ∧
      (∀ z : ℂ, ‖z‖ = r → weight z = T⁻¹ ∧ potential z = T) := by
  let A := max M (max 1 ((1 - b ^ 2)⁻¹))
  have hπ : 0 < 2 * Real.pi := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (A / (2 * Real.pi))
  let T := (n : ℝ) * (2 * Real.pi)
  have hA : A < T := (div_lt_iff₀ hπ).mp hn
  have hMT : M < T := (le_max_left _ _).trans_lt hA
  have hT1 : 1 < T := ((le_max_left 1 _).trans (le_max_right M _)).trans_lt hA
  have hbT : (1 - b ^ 2)⁻¹ < T := ((le_max_right 1 _).trans (le_max_right M _)).trans_lt hA
  have hgap : 0 < 1 - b ^ 2 := by nlinarith
  have hT : 0 < T := zero_lt_one.trans hT1
  have hi : T⁻¹ < 1 := by simpa using (inv_lt_inv₀ hT zero_lt_one).2 hT1
  let r := Real.sqrt (1 - T⁻¹)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 - T⁻¹ := Real.sq_sqrt (sub_nonneg.mpr hi.le)
  have hr1 : r < 1 := by nlinarith [inv_pos.mpr hT]
  have hbr : b < r := by
    have h := (inv_lt_inv₀ hT (inv_pos.mpr hgap)).2 hbT
    rw [inv_inv] at h
    by_contra! h'
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (add_nonneg hb hr)]
  refine ⟨r, T, hbr, hr1, hMT, hT1, fun z hz => ?_⟩
  have hzg : gap z = T⁻¹ := by simp [gap, hz, hr2]
  have hzh : height z = T := by simp [height, hzg]
  have hsin : Real.sin T = 0 := by
    simpa [T] using (Real.sin_add_nat_mul_two_pi 0 n)
  simp [weight, potential, hzg, hzh, hsin, T, Real.cos_nat_mul_two_pi]

private def origin : Disk := realPoint 0 (by norm_num)

-- Compactness gives a radius beyond the image of a fixed closed subdisk.
private lemma image_subdisk_bound (e : Disk ≃ₜ Disk) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ m : ℝ, m < 1 ∧ ∀ x : Disk, ‖(x : ℂ)‖ ≤ r → ‖(e x : ℂ)‖ ≤ m := by
  let K : Set Disk := {x | ‖(x : ℂ)‖ ≤ r}
  have hImage : Subtype.val '' K = Metric.closedBall (0 : ℂ) r := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using (show ‖(x : ℂ)‖ ≤ r from hx)
    · intro hz
      have hzr : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      exact ⟨⟨z, mem_disk (hzr.trans_lt hr')⟩, hzr, rfl⟩
  have hK : IsCompact K :=
    Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (hImage ▸ isCompact_closedBall 0 r)
  have hne : K.Nonempty := ⟨origin, by simpa [K, origin, realPoint] using hr⟩
  obtain ⟨x, _, hx⟩ := hK.exists_isMaxOn hne
    ((continuous_subtype_val.comp e.continuous).norm.continuousOn)
  exact ⟨‖(e x : ℂ)‖, norm_lt (e x).2, hx⟩

private def halfPoint (s : ℝ) (hs : |s| = 1) : Disk :=
  realPoint (s * (1 / 2)) (by rw [abs_mul, hs]; norm_num)

-- A ray stays outside the half-disk bound in its image coordinate. Its inverse
-- crosses the prescribed circle because the two endpoints lie on opposite sides.
private lemma ray_crosses (e : Disk ≃ₜ Disk) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (s : ℝ) (hs : |s| = 1) (hstart : ‖(e.symm (halfPoint s hs) : ℂ)‖ ≤ r) :
    ∃ x : Disk, ‖(x : ℂ)‖ = r ∧ (1 / 2 : ℝ) ≤ s * (e x : ℂ).re := by
  obtain ⟨m, hm, hbound⟩ := image_subdisk_bound e hr hr'
  let a := (max m (1 / 2) + 1) / 2
  have hmax : max m (1 / 2 : ℝ) < 1 := max_lt hm (by norm_num)
  have ha₀ : (1 / 2 : ℝ) ≤ a := by
    dsimp [a]
    linarith [le_max_right m (1 / 2 : ℝ)]
  have ha₁ : a < 1 := by dsimp [a]; linarith
  have hma : m < a := by
    dsimp [a]
    linarith [le_max_left m (1 / 2 : ℝ)]
  let p := projIcc (1 / 2) a ha₀
  have hp₀ (t : ℝ) : 0 ≤ (p t : ℝ) := (by norm_num : 0 ≤ (1 / 2 : ℝ)).trans (p t).2.1
  have hpt (t : ℝ) : |s * (p t : ℝ)| < 1 := by
    rw [abs_mul, hs, one_mul, abs_of_nonneg (hp₀ t)]
    exact (p t).2.2.trans_lt ha₁
  let R : ℝ → Disk := fun t => realPoint (s * (p t : ℝ)) (hpt t)
  have hR : Continuous R := by
    apply continuous_induced_rng.mpr
    change Continuous (fun t : ℝ => ((s * (p t : ℝ) : ℝ) : ℂ))
    exact Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_projIcc))
  let f : ℝ → ℝ := fun t => ‖(e.symm (R t) : ℂ)‖
  have hf : Continuous f := (continuous_subtype_val.comp (e.symm.continuous.comp hR)).norm
  have hfirst : f (1 / 2) ≤ r := by
    have hR0 : R (1 / 2) = halfPoint s hs := by
      apply Subtype.ext
      simp only [R, p, halfPoint, realPoint, projIcc_of_mem ha₀ (left_mem_Icc.mpr ha₀)]
    change ‖(e.symm (R (1 / 2)) : ℂ)‖ ≤ r
    rwa [hR0]
  have hlast : r ≤ f a := by
    by_contra! h
    have hh := hbound (e.symm (R a)) h.le
    have heq : ‖(R a : ℂ)‖ = a := by
      rw [norm_realPoint, abs_mul, hs, one_mul, abs_of_nonneg (hp₀ a)]
      simp only [p, projIcc_of_mem ha₀ (right_mem_Icc.mpr ha₀)]
    simp only [Homeomorph.apply_symm_apply, heq] at hh
    exact (not_le_of_gt hma) hh
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc ha₀ hf.continuousOn
    (show r ∈ Icc (f (1 / 2)) (f a) from ⟨hfirst, hlast⟩)
  refine ⟨e.symm (R t), heq, ?_⟩
  have hs2 : s * s = 1 := by
    have h := congrArg (fun u : ℝ => u ^ 2) hs
    nlinarith [sq_abs s]
  simp only [Homeomorph.apply_symm_apply]
  change (1 / 2 : ℝ) ≤ s * (s * (p t : ℝ))
  simpa only [← mul_assoc, hs2, one_mul, p, projIcc_of_mem ha₀ ht] using ht.1

private lemma fails_lower (e : Disk ≃ₜ Disk) {C p : ℝ} (hC : 0 < C) (hp : 0 < p) :
    ∃ x y : Disk, gdist weight x y < ENNReal.ofReal (C * (dist (e x) (e y)) ^ p) := by
  let x₀ := e.symm (halfPoint 1 (by norm_num))
  let y₀ := e.symm (halfPoint (-1) (by norm_num))
  let b := max ‖(x₀ : ℂ)‖ ‖(y₀ : ℂ)‖
  have hb : 0 ≤ b := (norm_nonneg _).trans (le_max_left _ _)
  have hb' : b < 1 := max_lt (norm_lt x₀.2) (norm_lt y₀.2)
  obtain ⟨r, T, hbr, hr, hT, hT1, hlevel⟩ := large_circle b ((2 * Real.pi) / C) hb hb'
  have hr0 : 0 ≤ r := hb.trans hbr.le
  have hT0 : 0 < T := zero_lt_one.trans hT1
  obtain ⟨x, hx, hx'⟩ := ray_crosses e hr0 hr 1 (by norm_num)
    (show ‖(x₀ : ℂ)‖ ≤ r from (le_max_left _ _).trans hbr.le)
  obtain ⟨y, hy, hy'⟩ := ray_crosses e hr0 hr (-1) (by norm_num)
    (show ‖(y₀ : ℂ)‖ ≤ r from (le_max_right _ _).trans hbr.le)
  have hd : 1 ≤ dist (e x) (e y) := by
    change 1 ≤ dist (e x : ℂ) (e y : ℂ)
    rw [dist_eq_norm]
    calc
      1 ≤ ((e x : ℂ) - (e y : ℂ)).re := by
        simp only [Complex.sub_re]
        linarith
      _ ≤ ‖(e x : ℂ) - (e y : ℂ)‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have hpow : 1 ≤ (dist (e x) (e y)) ^ p := by
    simpa using Real.rpow_le_rpow zero_le_one hd hp.le
  have hcirc : T⁻¹ * (2 * Real.pi) < C := by
    rw [mul_comm, ← div_eq_mul_inv, div_lt_iff₀ hT0]
    exact (div_lt_iff₀ hC).mp hT |>.trans_eq (mul_comm T C)
  refine ⟨x, y, (circle_bound hr0 hr (fun z hz => (hlevel z hz).1)
    (inv_nonneg.mpr hT0.le) hx hy).trans_lt ?_⟩
  apply (ENNReal.ofReal_lt_ofReal_iff (hC.trans_le (by simpa using mul_le_mul_of_nonneg_left hpow hC.le))).2
  exact hcirc.trans_le (by simpa using mul_le_mul_of_nonneg_left hpow hC.le)

private lemma fails_upper (e : Disk ≃ₜ Disk) {C p : ℝ} (hC : 0 < C) (hp : 0 < p) :
    ∃ x y : Disk, ENNReal.ofReal (C * (dist (e x) (e y)) ^ p) < gdist weight x y := by
  let M := C * (2 : ℝ) ^ p
  obtain ⟨r, T, hr0, hr, hT, _, hlevel⟩ :=
    large_circle 0 (M + potential origin) le_rfl zero_lt_one
  let y := realPoint r (by simpa [abs_of_pos hr0] using hr)
  have hnorm : ‖(y : ℂ)‖ = r := by simp [y, norm_realPoint, abs_of_pos hr0]
  have hpy : potential y = T := (hlevel y hnorm).2
  have hR : M < potential y - potential origin := by rw [hpy]; linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hd : dist (e origin) (e y) ≤ 2 := by
    change dist (e origin : ℂ) (e y : ℂ) ≤ 2
    calc
      _ ≤ ‖(e origin : ℂ)‖ + ‖(e y : ℂ)‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
      _ ≤ 2 := by linarith [norm_lt (e origin).2, norm_lt (e y).2]
  refine ⟨origin, y, ?_⟩
  calc
    _ ≤ ENNReal.ofReal M :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hd hp.le) hC.le)
    _ < ENNReal.ofReal (potential y - potential origin) :=
      (ENNReal.ofReal_lt_ofReal_iff (hM.trans_lt hR)).2 hR
    _ ≤ _ := potential_le_gdist origin y

private lemma distance_finite (w : ℂ → ℝ) (x y : Disk) : gdist w x y < ⊤ := by
  let γ : ℝ →ᴬ[ℝ] ℂ := ContinuousAffineMap.lineMap (x : ℂ) (y : ℂ)
  let c : SmoothPath x y :=
    ⟨γ, γ.contDiff.contDiffOn, ?_, by simp [γ, ContinuousAffineMap.coe_lineMap_eq],
      by simp [γ, ContinuousAffineMap.coe_lineMap_eq]⟩
  · exact (iInf_le (fun c : SmoothPath x y => ENNReal.ofReal (pathLength w c)) c).trans_lt
      ENNReal.ofReal_lt_top
  · intro t ht
    apply (convex_ball (0 : ℂ) 1).segment_subset x.2 y.2
    rw [segment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩

end OMA.S_mo_200790

open OMA.S_mo_200790

theorem OMA.solution : type_of% @OMA.S_mo_200790.main := by
  refine ⟨?_, weight, weight_smooth, fun _ hz => weight_pos hz, ?_, fun _ _ c => length_eq c,
    distance_finite weight, ?_⟩
  · let : ContractibleSpace Disk := Metric.contractibleSpace_ball zero_lt_one
    infer_instance
  · refine ⟨fun z => Real.log (weight z), weight_smooth.log (fun z hz => (weight_pos hz).ne'), ?_⟩
    intro z hz v₁ v₂
    rw [tensor, two_mul, Real.exp_add, Real.exp_log (weight_pos hz), pow_two]
  · intro e C p hC hp
    have hnonneg (x y : Disk) : 0 ≤ C * (dist (e x) (e y)) ^ p := by positivity
    obtain ⟨x₁, y₁, hl⟩ := fails_lower e hC hp
    obtain ⟨x₂, y₂, hu⟩ := fails_upper e hC hp
    refine ⟨⟨x₁, y₁, ?_⟩, ⟨x₂, y₂, ?_⟩⟩
    · simpa only [ENNReal.toReal_ofReal (hnonneg x₁ y₁)] using
        (ENNReal.toReal_lt_toReal (distance_finite weight x₁ y₁).ne ENNReal.ofReal_ne_top).2 hl
    · simpa only [ENNReal.toReal_ofReal (hnonneg x₂ y₂)] using
        (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (distance_finite weight x₂ y₂).ne).2 hu
