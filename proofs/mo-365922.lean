import OMAStatements.S_mo_365922

open Set MeasureTheory Filter AddCircle
open scoped Topology
open scoped Interval

namespace OMA.S_mo_365922

private theorem same_initial {L : ℝ} (hL : 0 < L) {f g d : ℝ → ℝ}
    (hf : ∀ x ∈ Icc 0 L, HasDerivWithinAt f (d x) (Icc 0 L) x)
    (hg : ∀ x ∈ Icc 0 L, HasDerivWithinAt g (d x) (Icc 0 L) x)
    (h0 : f 0 = g 0) : EqOn f g (Icc 0 L) := by
  apply eq_of_derivWithin_eq (fun x hx => (hf x hx).differentiableWithinAt)
    (fun x hx => (hg x hx).differentiableWithinAt) _ h0
  intro x hx
  have hx' : x ∈ Icc 0 L := ⟨hx.1, hx.2.le⟩
  rw [(hf x hx').derivWithin (uniqueDiffOn_Icc hL x hx'),
    (hg x hx').derivWithin (uniqueDiffOn_Icc hL x hx')]

private theorem integral_derivative {L x : ℝ} (hL : 0 ≤ L) (hx : x ∈ Icc 0 L)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 L)) :
    HasDerivWithinAt (fun u => ∫ s in 0..u, f s) (f x) (Icc 0 L) x := by
  let clamp : ℝ → ℝ := fun s => max 0 (min L s)
  have hc : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hmem : ∀ s, clamp s ∈ Icc 0 L :=
    fun _ => ⟨le_max_left _ _, max_le hL (min_le_left _ _)⟩
  have hid : ∀ s ∈ Icc 0 L, clamp s = s := by
    intro s hs
    simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
  have he : Continuous (fun s => f (clamp s)) :=
    continuousOn_univ.mp (hf.comp hc.continuousOn (fun s _ => hmem s))
  have hd := (intervalIntegral.integral_hasDerivAt_right (he.intervalIntegrable 0 x)
    he.aestronglyMeasurable.stronglyMeasurableAtFilter he.continuousAt).hasDerivWithinAt
    (s := Icc 0 L)
  rw [hid x hx] at hd
  refine hd.congr_of_mem (fun u hu => ?_) hx
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hu.1]
  intro s hs
  change f s = f (clamp s)
  rw [hid s ⟨hs.1, hs.2.trans hu.2⟩]


private theorem f_top_derivative {L H x : ℝ} (T : PlateField L H)
    (hx : x ∈ Icc 0 L) (hH : 0 ≤ H) :
    HasDerivWithinAt (fun s => T.f (s, H)) (T.dx (x, H)) (Icc 0 L) x := by
  let e : ℝ →L[ℝ] Point :=
    (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)
  have he : HasDerivWithinAt (fun s : ℝ => (s, H)) ((1 : ℝ), 0) (Icc 0 L) x := by
    have h := (e.hasFDerivAt.add (hasFDerivAt_const (0, H) x)).hasDerivAt
    simpa [e, Pi.add_def] using h.hasDerivWithinAt (s := Icc 0 L)
  have ht := T.grad (x, H) ⟨hx, hH, le_rfl⟩
  have hm : MapsTo (fun s : ℝ => (s, H)) (Icc 0 L) (rectangle L H) :=
    fun s hs => ⟨hs, hH, le_rfl⟩
  simpa [Function.comp_def] using ht.comp_hasDerivWithinAt x he hm

private theorem fluid_derivative {L H α ti : ℝ} (T : PlateField L H)
    (hL : 0 ≤ L) (hH : 0 ≤ H) :
    ∀ x ∈ Icc 0 L, HasDerivWithinAt (fluid α ti T)
      (α * (T.f (x, H) - fluid α ti T x)) (Icc 0 L) x := by
  intro x hx
  have hA : HasDerivWithinAt (fun s : ℝ => Real.exp (-α * s))
      (Real.exp (-α * x) * -α) (Icc 0 L) x := by
    simpa using (((hasDerivAt_id x).const_mul (-α)).exp).hasDerivWithinAt (s := Icc 0 L)
  have hc : ContinuousOn (fun s => Real.exp (α * s) * T.f (s, H)) (Icc 0 L) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (fun s hs => (f_top_derivative T hs hH).continuousWithinAt)
  have hB := ((integral_derivative hL hx hc).const_mul α).const_add ti
  have hexp : Real.exp (-α * x) * Real.exp (α * x) = 1 := by
    rw [← Real.exp_add, show -α * x + α * x = 0 by ring, Real.exp_zero]
  unfold fluid
  refine (hA.mul hB).congr_deriv ?_
  linear_combination (α * T.f (x, H)) * hexp

private theorem eliminated_iff {L H α ζ γ ti : ℝ} (hL : 0 < L) (hH : 0 ≤ H)
    (T : PlateField L H) (t : ℝ → ℝ) :
    Coupled α ζ γ ti T t ↔ Eliminated α ζ γ ti T ∧ EqOn t (fluid α ti T) (Icc 0 L) := by
  constructor
  · intro ht
    have weighted (f : ℝ → ℝ)
        (hf : ∀ x ∈ Icc 0 L, HasDerivWithinAt f (α * (T.f (x, H) - f x)) (Icc 0 L) x) :
        ∀ x ∈ Icc 0 L, HasDerivWithinAt (fun s => Real.exp (α * s) * f s)
          (Real.exp (α * x) * α * T.f (x, H)) (Icc 0 L) x := by
      intro x hx
      refine ((((hasDerivAt_id x).const_mul α).exp.hasDerivWithinAt).mul (hf x hx)).congr_deriv ?_
      simp only [id_eq, mul_one]
      ring
    have h := same_initial hL (weighted t fun x hx => (ht.2.2 x hx).1)
      (weighted (fluid α ti T) (fluid_derivative T hL.le hH)) (by simp [ht.2.1, fluid])
    have he : EqOn t (fluid α ti T) (Icc 0 L) :=
      fun x hx => mul_left_cancel₀ (Real.exp_ne_zero _) (h hx)
    exact ⟨⟨ht.1, fun x hx => by simpa only [he hx] using (ht.2.2 x hx).2⟩, he⟩
  · rintro ⟨hT, ht⟩
    refine ⟨hT.1, ?_, ?_⟩
    · rw [ht (show 0 ∈ Icc 0 L from ⟨le_rfl, hL.le⟩)]
      simp [fluid]
    · intro x hx
      refine ⟨?_, by rw [ht hx]; exact hT.2 x hx⟩
      rw [ht hx]
      exact (fluid_derivative T hL.le hH x hx).congr_of_mem (fun s hs => ht hs) hx

private theorem flux_balance {L H γ : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H)
    (T : PlateField L H) (hT : Plate γ T) : (∫ x in 0..L, T.dy (x, H)) = γ * L := by
  classical
  let X p := if p ∈ interiorRect L H then T.gradX p else 0
  let Y p := if p ∈ interiorRect L H then T.gradY p else 0
  have hzero : (fun p => X p (1, 0) + Y p (0, 1)) = fun _ => 0 := by
    funext p
    by_cases hp : p ∈ interiorRect L H
    · simpa [X, Y, hp] using T.harmonic p hp
    · simp [X, Y, hp]
  have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le T.dx T.dy X Y
    (0, 0) (L, H) ⟨hL, hH⟩
    (by simpa [rectangle, ← Icc_prod_Icc] using T.cx)
    (by simpa [rectangle, ← Icc_prod_Icc] using T.cy)
    (fun p hp => by simpa [X, show p ∈ interiorRect L H from hp] using T.derivX p hp)
    (fun p hp => by simpa [Y, show p ∈ interiorRect L H from hp] using T.derivY p hp)
    (by rw [hzero]; exact integrableOn_zero)
  have hb : (∫ x in 0..L, T.dy (x, 0)) = γ * L := by
    calc
      _ = ∫ _ in 0..L, γ :=
        intervalIntegral.integral_congr (fun x hx => hT.2 x (by rwa [uIcc_of_le hL] at hx))
      _ = _ := by simp [intervalIntegral.integral_const, mul_comm]
  have hs (a : ℝ) (ha : a = 0 ∨ a = L) : (∫ y in 0..H, T.dx (a, y)) = 0 := by
    rw [show (∫ y in 0..H, T.dx (a, y)) = ∫ _ in 0..H, (0 : ℝ) from
      intervalIntegral.integral_congr (fun y hy => by
        rw [uIcc_of_le hH] at hy
        rcases ha with rfl | rfl
        · exact (hT.1 y hy).1
        · exact (hT.1 y hy).2), intervalIntegral.integral_zero]
  simp only [hzero, integral_zero, hb, hs 0 (Or.inl rfl), hs L (Or.inr rfl),
    add_zero, sub_zero] at h
  linarith

private theorem top_flux_regular {L H α ζ γ ti : ℝ} (hH : 0 ≤ H)
    (T : PlateField L H) (t : ℝ → ℝ) (h : Coupled α ζ γ ti T t) :
    let q := fun x => T.dy (x, H)
    ∃ d : ℝ → ℝ, ContinuousOn d (Icc 0 L) ∧
      ∀ x ∈ Icc 0 L, HasDerivWithinAt q (d x) (Icc 0 L) x := by
  have hm : MapsTo (fun x : ℝ => (x, H)) (Icc 0 L) (rectangle L H) :=
    fun x hx => ⟨hx, hH, le_rfl⟩
  refine ⟨fun x => ζ * T.dx (x, H) - α * T.dy (x, H),
    ((T.cx.comp (by fun_prop) hm).const_mul ζ).sub ((T.cy.comp (by fun_prop) hm).const_mul α), ?_⟩
  intro x hx
  refine (((f_top_derivative T hx hH).sub (h.2.2 x hx).1).const_mul ζ).congr_of_mem
    (fun s hs => (h.2.2 s hs).2) hx |>.congr_deriv ?_
  dsimp only
  rw [(h.2.2 x hx).2]
  ring

private theorem flux_fluid {L H α ζ γ ti : ℝ} (hL : 0 < L) (hH : 0 ≤ H)
    (hζ : ζ ≠ 0) (T : PlateField L H) (t : ℝ → ℝ) (h : Coupled α ζ γ ti T t) :
    EqOn t (fluxFluid α ζ ti (fun x => T.dy (x, H))) (Icc 0 L) := by
  have hc : ContinuousOn (fun x => T.dy (x, H)) (Icc 0 L) :=
    T.cy.comp (by fun_prop) (fun x hx => ⟨hx, hH, le_rfl⟩)
  apply same_initial hL (d := fun x => (α / ζ) * T.dy (x, H))
  · intro x hx
    refine ((h.2.2 x hx).1).congr_deriv ?_
    rw [(h.2.2 x hx).2]
    field_simp
  · exact fun x hx => ((integral_derivative hL.le hx hc).const_mul (α / ζ)).const_add ti
  · simp [fluxFluid, h.2.1]


private def linearPart (a b : ℝ) : Point →L[ℝ] ℝ :=
  a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ

private theorem linearPart_apply (a b : ℝ) (p : Point) :
    linearPart a b p = a * p.1 + b * p.2 := by
  simp [linearPart]

private theorem linearPart_norm (a b : ℝ) : ‖linearPart a b‖ ≤ ‖a‖ + ‖b‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  rw [linearPart_apply]
  calc
    _ ≤ ‖a‖ * ‖p.1‖ + ‖b‖ * ‖p.2‖ := by simpa only [norm_mul] using norm_add_le (a * p.1) (b * p.2)
    _ ≤ (‖a‖ + ‖b‖) * ‖p‖ := by
      rw [add_mul, Prod.norm_def]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))

/-- Differentiate a series on a convex set using a summable bound on its derivatives. -/
private theorem series_derivative {ι : Type*} {s : Set Point} {p : Point}
    {f : ι → Point → ℝ} {a b : ι → Point → ℝ} {M : ι → ℝ}
    (hs : Convex ℝ s) (hp : p ∈ s) (hM : Summable M)
    (hf : ∀ x ∈ s, Summable (fun i => f i x))
    (hd : ∀ i x, x ∈ s → HasFDerivWithinAt (f i) (linearPart (a i x) (b i x)) s x)
    (hb : ∀ i x, x ∈ s → ‖a i x‖ + ‖b i x‖ ≤ M i) :
    HasFDerivWithinAt (fun x => ∑' i, f i x)
      (linearPart (∑' i, a i p) (∑' i, b i p)) s p := by
  let r := fun (i : ι) (x : Point) =>
    ‖x - p‖⁻¹ * (f i x - f i p - linearPart (a i p) (b i p) (x - p))
  have hr (i : ι) : Tendsto (r i) (𝓝[s] p) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [r, norm_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      using hasFDerivWithinAt_iff_tendsto.mp (hd i p hp)
  have hbound (i : ι) (x : Point) (hx : x ∈ s) : ‖r i x‖ ≤ 2 * M i := by
    have hl := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le (hd i)
      (fun z hz => (linearPart_norm _ _).trans (hb i z hz)) hp hx
    have he := (linearPart (a i p) (b i p)).le_opNorm (x - p)
    have he' := mul_le_mul_of_nonneg_right ((linearPart_norm _ _).trans (hb i p hp)) (norm_nonneg (x - p))
    have hm : 0 ≤ M i := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hb i p hp)
    have htotal := (norm_sub_le _ _).trans (add_le_add hl (he.trans he'))
    by_cases hxp : x = p
    · simp [hxp, r, hm]
    · have hn : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxp)
      dsimp [r]
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn.le), ← div_eq_inv_mul]
      exact (div_le_iff₀ hn).mpr (by rw [← Real.norm_eq_abs]; linarith)
  have ht := tendsto_tsum_of_dominated_convergence (hM.mul_left 2) hr
    ((eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[s] p, x ∈ s).mono (fun x hx i => hbound i x hx))
  simp only [tsum_zero] at ht
  rw [hasFDerivWithinAt_iff_tendsto]
  apply (tendsto_zero_iff_norm_tendsto_zero.mp ht).congr'
  filter_upwards [(eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[s] p, x ∈ s)] with x hx
  have ha : Summable (fun i => a i p) := hM.of_norm_bounded (fun i => by linarith [hb i p hp, norm_nonneg (b i p)])
  have hb' : Summable (fun i => b i p) := hM.of_norm_bounded (fun i => by linarith [hb i p hp, norm_nonneg (a i p)])
  simp only [linearPart_apply]
  rw [tsum_mul_left, ((hf x hx).sub (hf p hp)).tsum_sub ((ha.mul_right _).add (hb'.mul_right _)),
    (hf x hx).tsum_sub (hf p hp), (ha.mul_right _).tsum_add (hb'.mul_right _),
    tsum_mul_right, tsum_mul_right, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]


private theorem fourier_cosine {L : ℝ} (hL : 0 < L) (n : ℤ) (x : ℝ) :
    (fourier n (x : AddCircle (2 * L))).re = Real.cos (frequency L n * x) := by
  rw [fourier_coe_apply, Complex.exp_re]
  have hphase : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (x : ℂ) / (2 * (L : ℂ))) =
      ((n : ℝ) * Real.pi / L * x : ℝ) * Complex.I := by
    push_cast
    field_simp <;> ring
  rw [show (↑(2 * L) : ℂ) = 2 * (L : ℂ) by push_cast; ring, hphase]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one, Real.exp_zero, one_mul]
  have hn : (n.natAbs : ℝ) = |(n : ℝ)| := by
    cases n with
    | ofNat n => simp
    | negSucc n => simp [Int.cast_negSucc, abs_of_nonpos (show -1 + -(n : ℝ) ≤ 0 by linarith)]
  have habs : |(n : ℝ) * Real.pi / L * x| = frequency L n * |x| := by
    rw [abs_mul, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hL, frequency, hn]
  have hfreq : 0 ≤ frequency L n := by unfold frequency; positivity
  rw [← Real.cos_abs ((n : ℝ) * Real.pi / L * x), habs,
    ← show |frequency L n * x| = frequency L n * |x| by rw [abs_mul, abs_of_nonneg hfreq], Real.cos_abs]

/-- Reflect the flux evenly, then use Parseval on the piecewise derivative. -/
private theorem flux_fourier {L : ℝ} (hL : 0 < L) (q d : ℝ → ℝ)
    (hc : ContinuousOn d (Icc 0 L))
    (hd : ∀ x ∈ Icc 0 L, HasDerivWithinAt q (d x) (Icc 0 L) x) :
    Summable (fun n => ‖coefficient L q n‖) ∧
      ∀ x ∈ Icc 0 L, HasSum (fun n => coefficient L q n * Real.cos (frequency L n * x)) (q x) := by
  classical
  let P := 2 * L
  let : Fact (0 < P) := ⟨by dsimp [P]; positivity⟩
  let F (x : ℝ) : ℂ := (q |x| : ℂ)
  let D (x : ℝ) : ℂ := ((if x < 0 then -(d |x|) else d |x| : ℝ) : ℂ)
  have he : -L + P = L := by dsimp [P]; ring
  have hab : -L < L := by linarith
  have hq : ContinuousOn q (Icc 0 L) := fun x hx => (hd x hx).continuousWithinAt
  have hmaps : MapsTo abs (Icc (-L) L) (Icc 0 L) :=
    fun x hx => ⟨abs_nonneg _, abs_le.mpr hx⟩
  have hF : ContinuousOn F (Icc (-L) L) :=
    Complex.continuous_ofReal.comp_continuousOn (hq.comp continuous_abs.continuousOn hmaps)
  have hEq : F (-L) = F (-L + P) := by simp [F, he]
  let E : C(AddCircle P, ℂ) :=
    ⟨liftIoc P (-L) F, liftIoc_continuous hEq (by rwa [he])⟩
  have hE (x : ℝ) (hx : x ∈ Icc (-L) L) : E (x : AddCircle P) = F x := by
    change liftIoc P (-L) F _ = _
    obtain h | h := hx.1.eq_or_lt
    · rw [← h, ← coe_add_period P (-L), liftIoc_coe_apply (by rw [he]; exact ⟨hab, le_rfl⟩), ← hEq]
    · apply liftIoc_coe_apply
      exact ⟨h, by rw [he]; exact hx.2⟩
  let clamp (x : ℝ) := max 0 (min L |x|)
  have hccl : Continuous clamp := continuous_const.max (continuous_const.min continuous_abs)
  have hcb : ∀ x, clamp x ∈ Icc 0 L := fun x => ⟨le_max_left _ _, max_le hL.le (min_le_left _ _)⟩
  have hcc : Continuous (fun x => (d (clamp x) : ℂ)) :=
    Complex.continuous_ofReal.comp
      (continuousOn_univ.mp (hc.comp hccl.continuousOn (fun x _ => hcb x)))
  have hcl (x : ℝ) (hx : x ∈ Icc (-L) L) : clamp x = |x| := by
    dsimp [clamp]
    rw [min_eq_right (hmaps hx).2, max_eq_right (abs_nonneg _)]
  obtain ⟨B, _, hB⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) L).Nonempty from ⟨0, le_rfl, hL.le⟩) hc.norm
  have hDlp : MemLp D 2 (volume.restrict (Ioc (-L) L)) := by
    have hD' : MemLp (fun x : ℝ => if x < 0 then -(d (clamp x) : ℂ) else (d (clamp x) : ℂ))
        2 (volume.restrict (Ioc (-L) L)) := by
      apply MemLp.of_bound ((hcc.neg.measurable.ite measurableSet_Iio hcc.measurable).aestronglyMeasurable) ‖d B‖
      exact Eventually.of_forall (fun x => by split <;> simpa using hB (hcb x))
    refine (memLp_congr_ae ?_).mp hD'
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    dsimp [D]
    rw [hcl x (Ioc_subset_Icc_self hx)]
    split <;> simp_all
  have hDint : IntervalIntegrable D volume (-L) L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    exact hDlp.integrable (by norm_num)
  have hfd (x : ℝ) (hx : x ∈ Ioo (-L) L) : HasDerivWithinAt F (D x) (Ioi x) x := by
    let e (x : ℝ) := if x < 0 then -(d |x|) else d |x|
    have hr : HasDerivWithinAt (fun x => q |x|) (e x) (Ioi x) x := by
      by_cases hx0 : x < 0
      · have hm : -x ∈ Ioo 0 L := ⟨neg_pos.mpr hx0, neg_lt.mpr hx.1⟩
        have hder := ((hd (-x) (Ioo_subset_Icc_self hm)).hasDerivAt
          (Icc_mem_nhds hm.1 hm.2)).comp x ((hasDerivAt_id x).neg)
        have hh := hder.hasDerivWithinAt (s := Ioi x) |>.congr_of_eventuallyEq (f₁ := fun y => q |y|)
          (by filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx0)] with y hy
              simp [abs_of_neg (show y < 0 from hy), Function.comp_def]) (by simp [abs_of_neg hx0])
        simpa [e, hx0, abs_of_neg hx0, Function.comp_def] using hh
      · have hx0' : 0 ≤ x := le_of_not_gt hx0
        have hI : Iio L ∈ 𝓝[Ioi x] x := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2)
        have hIcc : Icc 0 L ∈ 𝓝[Ioi x] x :=
          Filter.mem_of_superset (inter_mem hI (self_mem_nhdsWithin : Ioi x ∈ 𝓝[Ioi x] x))
            (fun y (hy : y ∈ Iio L ∩ Ioi x) => ⟨hx0'.trans hy.2.le, hy.1.le⟩)
        have hd' := (hd x ⟨hx0', hx.2.le⟩).mono_of_mem_nhdsWithin hIcc
        exact (hd'.congr_of_eventuallyEq
          (by filter_upwards [self_mem_nhdsWithin] with y hy
              rw [abs_of_nonneg (hx0'.trans (show x < y from hy).le)])
          (by simp [abs_of_nonneg hx0'])).congr_deriv (by simp [e, hx0, abs_of_nonneg hx0'])
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt x hr
  let C := fun n => fourierCoeff E n
  let A := fun n => fourierCoeffOn hab D n
  have hC (n : ℤ) : C n = fourierCoeffOn hab F n := by
    have h := fourierCoeff_liftIoc_eq (T := P) (a := -L) F n
    simpa [C, E, he] using h
  have hAs : Summable (fun n => ‖A n‖ ^ 2) := (hasSum_sq_fourierCoeffOn hab hDlp).summable
  have hps : Summable (fun n : ℤ => 1 / (n.natAbs : ℝ) ^ 2) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have h := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
    exact ⟨by simpa using h, by simpa using h⟩
  have hCs : Summable (fun n => ‖C n‖) := by
    have hs := (hAs.add hps).mul_left (L / Real.pi)
    have hz : Summable (fun n : ℤ => if n = 0 then ‖C 0‖ else 0) :=
      summable_of_ne_finset_zero (s := {0}) (by intro n hn; simp_all)
    refine (hs.add hz).of_norm_bounded (fun n => ?_)
    by_cases hn : n = 0
    · simp [hn, show 0 ≤ L / Real.pi by positivity]; positivity
    · simp only [Pi.add_apply, if_neg hn, add_zero, norm_norm]
      rw [hC, fourierCoeffOn_of_hasDeriv_right hab hn
        (by simpa [uIcc_of_le hab.le] using hF)
        (by simpa [min_eq_left hab.le, max_eq_right hab.le] using hfd) hDint]
      rw [show F L = F (-L) by simp [F], sub_self, mul_zero, zero_sub, norm_mul, norm_neg,
        norm_mul, norm_div, norm_one]
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one, Complex.norm_intCast, A]
      have hnn : (0 : ℝ) < n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
      have ht := sq_nonneg (‖fourierCoeffOn hab D n‖ - 1 / (n.natAbs : ℝ))
      have hfac : 0 ≤ L / Real.pi := by positivity
      have hL' : ‖(L : ℂ) - ((-L : ℝ) : ℂ)‖ = 2 * L := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; ring
      have hInt : |(n : ℝ)| = n.natAbs := by
        cases n with
        | ofNat n => simp
        | negSucc n => simp [Int.cast_negSucc, abs_of_nonpos (show -1 + -(n : ℝ) ≤ 0 by linarith)]
      rw [hL', hInt, norm_neg]
      simp only [Complex.norm_ofNat]
      let z := ‖fourierCoeffOn hab D n‖
      let w : ℝ := n.natAbs
      change 1 / (2 * Real.pi * w) * (2 * L * z) ≤ L / Real.pi * (z ^ 2 + 1 / w ^ 2)
      have hsq : 2 * (z / w) ≤ z ^ 2 + 1 / w ^ 2 := by
        rw [div_eq_mul_inv, one_div, ← inv_pow]
        nlinarith [sq_nonneg (z - w⁻¹)]
      calc
        _ = (L / Real.pi) * (2 * (z / w)) / 2 := by
          field_simp [show w ≠ 0 from hnn.ne', Real.pi_pos.ne'] <;> ring
        _ ≤ (L / Real.pi) * (z ^ 2 + 1 / w ^ 2) / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hfac) (by norm_num)
        _ ≤ _ := by
          have hn : 0 ≤ (L / Real.pi) * (z ^ 2 + 1 / w ^ 2) := by positivity
          linarith
  have hre (n : ℤ) : (C n).re = coefficient L q n := by
    rw [hC, fourierCoeffOn_eq_integral]
    have ha : L - -L = P := by dsimp [P]; ring
    rw [ha]
    let g (x : ℝ) := (fourier (-n) (x : AddCircle P)) * F x
    have hg : ContinuousOn g (Icc (-L) L) :=
      (((fourier (-n)).continuous.comp (by fun_prop : Continuous (fun x : ℝ => (x : AddCircle P)))).continuousOn).mul hF
    have hgi : IntervalIntegrable g volume (-L) L := hg.intervalIntegrable_of_Icc hab.le
    have hint : (∫ x in -L..L, g x).re = ∫ x in -L..L, q |x| * Real.cos (frequency L n * x) := by
      change Complex.reCLM (∫ x in -L..L, g x) = _
      rw [← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM hgi]
      apply intervalIntegral.integral_congr
      intro x hx
      change (g x).re = _
      change ((fourier (-n) (x : AddCircle P)) * (q |x| : ℂ)).re = _
      rw [Complex.mul_re, fourier_cosine hL]
      simp [frequency, mul_comm]
    change ((1 / P : ℝ) • (∫ x in -L..L, g x)).re = _
    rw [Complex.smul_re, hint]
    let v (x : ℝ) := q |x| * Real.cos (frequency L n * x)
    have hv : ContinuousOn v (Icc (-L) L) := (hq.comp continuous_abs.continuousOn hmaps).mul (by fun_prop)
    have hv₁ : IntervalIntegrable v volume (-L) 0 :=
      (hv.mono (show Icc (-L) 0 ⊆ Icc (-L) L from fun x hx =>
        ⟨hx.1, hx.2.trans hL.le⟩)).intervalIntegrable_of_Icc (neg_nonpos.mpr hL.le)
    have hv₂ : IntervalIntegrable v volume 0 L :=
      (hv.mono (show Icc 0 L ⊆ Icc (-L) L from fun x hx =>
        ⟨(neg_nonpos.mpr hL.le).trans hx.1, hx.2⟩)).intervalIntegrable_of_Icc hL.le
    have heven : (∫ x in -L..0, v x) = ∫ x in 0..L, v x := by
      rw [← show (∫ x in 0..L, v (-x)) = ∫ x in -L..0, v x by simpa using intervalIntegral.integral_comp_neg (a := 0) (b := L) v]
      simp [v, mul_neg]
    change (1 / P) * (∫ x in -L..L, v x) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals hv₁ hv₂, heven, coefficient]
    rw [show (∫ x in 0..L, v x) = ∫ x in 0..L, q x * Real.cos (frequency L n * x) from
      intervalIntegral.integral_congr (fun x hx => by
        rw [uIcc_of_le hL.le] at hx
        simp [v, abs_of_nonneg hx.1])]
    dsimp [P]
    field_simp
    ring
  refine ⟨hCs.of_norm_bounded (fun n => by rw [norm_norm, ← hre]; exact Complex.abs_re_le_norm _), ?_⟩
  intro x hx
  have hp : x ∈ Icc (-L) L := ⟨by linarith [hx.1], hx.2⟩
  have hm : -x ∈ Icc (-L) L := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h1 := has_pointwise_sum_fourier_series_of_summable hCs.of_norm (x : AddCircle P)
  have h2 := has_pointwise_sum_fourier_series_of_summable hCs.of_norm ((-x : ℝ) : AddCircle P)
  have h := Complex.reCLM.hasSum ((h1.add h2).mul_left (1 / 2 : ℂ))
  convert h using 1
  · funext n
    have hRe : (fourier n ((-x : ℝ) : AddCircle P)).re = (fourier n (x : AddCircle P)).re := by
      change (fourier n ((-x : ℝ) : AddCircle (2 * L))).re = (fourier n (x : AddCircle (2 * L))).re
      rw [fourier_cosine hL, fourier_cosine hL]; simp [mul_neg]
    have hIm : (fourier n ((-x : ℝ) : AddCircle P)).im = -(fourier n (x : AddCircle P)).im := by
      rw [fourier_coe_apply, fourier_coe_apply, Complex.exp_im, Complex.exp_im]
      push_cast
      rw [mul_neg, neg_div, Complex.neg_re, Complex.neg_im]
      have h0 : ((2 : ℂ) * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (P : ℂ)).re = 0 := by
        rw [show (2 : ℂ) * Real.pi * Complex.I * (n : ℂ) * (x : ℂ) / (P : ℂ) =
          ((2 * Real.pi * n * x / P : ℝ) : ℂ) * Complex.I by push_cast; ring]
        simp [Complex.mul_re]
      simp [h0]
    change coefficient L q n * _ = ((1 / 2 : ℂ) * (C n * _ + C n * _)).re
    rw [Complex.mul_re, Complex.add_re, Complex.mul_re (C n), Complex.mul_re (C n), hRe, hIm, hre]
    rw [show (fourier n (x : AddCircle P)).re = Real.cos (frequency L n * x) from fourier_cosine hL n x]
    norm_num
    ring
  · rw [show E (x : AddCircle P) = F x from hE x hp, show E ((-x : ℝ) : AddCircle P) = F (-x) from hE (-x) hm]
    simp [F, abs_of_nonneg hx.1, Complex.mul_re, Complex.add_re]
    ring


private noncomputable def v (H k c : ℝ) (p : Point) : ℝ :=
  c * Real.cos (k * p.1) * Real.cosh (k * p.2) / (k * Real.sinh (k * H))

private noncomputable def vx (H k c : ℝ) (p : Point) : ℝ :=
  -c * Real.sin (k * p.1) * Real.cosh (k * p.2) / Real.sinh (k * H)

private noncomputable def vy (H k c : ℝ) (p : Point) : ℝ :=
  c * Real.cos (k * p.1) * Real.sinh (k * p.2) / Real.sinh (k * H)

private noncomputable def vxx (H k c : ℝ) (p : Point) : ℝ :=
  -k * c * Real.cos (k * p.1) * Real.cosh (k * p.2) / Real.sinh (k * H)

private noncomputable def vxy (H k c : ℝ) (p : Point) : ℝ :=
  -k * c * Real.sin (k * p.1) * Real.sinh (k * p.2) / Real.sinh (k * H)

private theorem mode_derivatives {H k c : ℝ} (hH : 0 < H) (hk : 0 ≤ k) (p : Point) :
    HasFDerivAt (v H k c) (linearPart (vx H k c p) (vy H k c p)) p ∧
      HasFDerivAt (vx H k c) (linearPart (vxx H k c p) (vxy H k c p)) p ∧
      HasFDerivAt (vy H k c) (linearPart (vxy H k c p) (-vxx H k c p)) p := by
  by_cases h : k = 0
  · subst k
    have hf : v H 0 c = fun _ => 0 := by funext z; simp [v]
    have hfx : vx H 0 c = fun _ => 0 := by funext z; simp [vx]
    have hfy : vy H 0 c = fun _ => 0 := by funext z; simp [vy]
    rw [hf, hfx, hfy]
    simp only [vxx, vxy, zero_mul, zero_div, neg_zero, linearPart, zero_smul, add_zero]
    exact ⟨hasFDerivAt_const _ _, hasFDerivAt_const _ _, hasFDerivAt_const _ _⟩
  have hs : Real.sinh (k * H) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr (mul_pos (lt_of_le_of_ne hk (Ne.symm h)) hH))
  have hx := (hasFDerivAt_fst (p := p) (𝕜 := ℝ)).const_mul k
  have hy := (hasFDerivAt_snd (p := p) (𝕜 := ℝ)).const_mul k
  have eqmap {f : Point → ℝ} {D : Point →L[ℝ] ℝ} {a b : ℝ}
      (hd : HasFDerivAt f D p) (he : ∀ z : Point, D z = a * z.1 + b * z.2) :
      HasFDerivAt f (linearPart a b) p := by
    convert hd using 1
    apply ContinuousLinearMap.ext
    intro z
    rw [linearPart_apply, he]
  have divConst {f : Point → ℝ} {D : Point →L[ℝ] ℝ} (h : HasFDerivAt f D p) (r : ℝ) :
      HasFDerivAt (fun z => f z / r) (r⁻¹ • D) p := by
    rw [show (fun z => f z / r) = r⁻¹ • f by funext z; change _ = r⁻¹ * f z; ring]
    exact h.const_smul r⁻¹
  refine ⟨eqmap (divConst ((hx.cos.const_mul c).mul hy.cosh) _) ?_,
    eqmap (divConst ((hx.sin.const_mul (-c)).mul hy.cosh) _) ?_,
    eqmap (divConst ((hx.cos.const_mul c).mul hy.sinh) _) ?_⟩ <;>
      intro z <;> simp [v, vx, vy, vxx, vxy, smul_eq_mul] <;> field_simp <;> ring

private theorem freq_nonneg {L : ℝ} (hL : 0 < L) (n : ℤ) : 0 ≤ frequency L n := by
  unfold frequency
  positivity

private theorem freq_base_le {L : ℝ} (hL : 0 < L) {n : ℤ} (hn : n ≠ 0) :
    Real.pi / L ≤ frequency L n := by
  have h : (1 : ℝ) ≤ n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hn
  rw [frequency]
  exact div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right h Real.pi_pos.le) hL.le

private theorem mode_bounds {L H R : ℝ} (hL : 0 < L) (hH : 0 < H) (hR : R ≤ H)
    (n : ℤ) (c : ℝ) (p : Point) (hy : p.2 ∈ Icc 0 R) :
    let μ := Real.pi / L
    let B := 2 / (1 - Real.exp (-2 * μ * H))
    ‖v H (frequency L n) c p‖ ≤ (B / μ) * ‖c‖ ∧
    ‖vx H (frequency L n) c p‖ ≤ B * ‖c‖ ∧
    ‖vy H (frequency L n) c p‖ ≤ B * ‖c‖ ∧
    (R < H → ‖vxx H (frequency L n) c p‖ ≤ B / (H - R) * ‖c‖ ∧
      ‖vxy H (frequency L n) c p‖ ≤ B / (H - R) * ‖c‖) := by
  dsimp only
  let μ := Real.pi / L
  let B := 2 / (1 - Real.exp (-2 * μ * H))
  let k := frequency L n
  change ‖v H k c p‖ ≤ (B / μ) * ‖c‖ ∧ ‖vx H k c p‖ ≤ B * ‖c‖ ∧
    ‖vy H k c p‖ ≤ B * ‖c‖ ∧
    (R < H → ‖vxx H k c p‖ ≤ B / (H - R) * ‖c‖ ∧ ‖vxy H k c p‖ ≤ B / (H - R) * ‖c‖)
  have hμ : 0 < μ := div_pos Real.pi_pos hL
  have hden : 0 < 1 - Real.exp (-2 * μ * H) := by
    have h : -2 * μ * H < 0 := by nlinarith
    linarith [(Real.exp_lt_one_iff.mpr h)]
  have hB : 0 < B := by exact div_pos (by norm_num) hden
  by_cases hn : n = 0
  · have hk : k = 0 := by simp [k, hn, frequency]
    rw [hk]
    simp only [v, vx, vy, vxx, vxy, zero_mul, Real.sinh_zero, mul_zero, div_zero, norm_zero]
    exact ⟨by positivity, by positivity, by positivity, fun h => ⟨by positivity, by positivity⟩⟩
  have hkμ : μ ≤ k := freq_base_le hL hn
  have hk : 0 < k := hμ.trans_le hkμ
  have hs : 0 < Real.sinh (k * H) := Real.sinh_pos_iff.mpr (mul_pos hk hH)
  have hcosh : Real.cosh (k * p.2) ≤ Real.exp (k * p.2) := by
    rw [Real.cosh_eq]
    have h := Real.exp_le_exp.mpr (show -(k * p.2) ≤ k * p.2 by linarith [mul_nonneg hk.le hy.1])
    linarith
  have hsinh : Real.sinh (k * p.2) ≤ Real.exp (k * p.2) := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (k * p.2), Real.exp_pos (-(k * p.2))]
  have hsinh0 : 0 ≤ Real.sinh (k * p.2) := Real.sinh_nonneg_iff.mpr (mul_nonneg hk.le hy.1)
  have hs' : Real.sinh (k * H) ≥ Real.exp (k * H) * (1 - Real.exp (-2 * μ * H)) / 2 := by
    rw [Real.sinh_eq]
    have he := Real.exp_le_exp.mpr (show -2 * k * H ≤ -2 * μ * H by nlinarith)
    have ht := mul_le_mul_of_nonneg_left he (Real.exp_pos (k * H)).le
    rw [← Real.exp_add, show k * H + -2 * k * H = -(k * H) by ring] at ht
    linarith
  have he : Real.exp (k * p.2) / Real.sinh (k * H) ≤ B * Real.exp (-(k * (H - p.2))) := by
    rw [div_le_iff₀ hs]
    calc
      Real.exp (k * p.2) = (B * Real.exp (-(k * (H - p.2)))) *
          (Real.exp (k * H) * (1 - Real.exp (-2 * μ * H)) / 2) := by
        have hex : Real.exp (-(k * (H - p.2))) * Real.exp (k * H) = Real.exp (k * p.2) := by
          rw [← Real.exp_add]; congr 1; ring
        have hfactor : B * ((1 - Real.exp (-2 * μ * H)) / 2) = 1 := by
          dsimp only [B]
          field_simp [hden.ne']
          exact div_self (ne_of_gt (show 0 < 1 - Real.exp (-(2 * μ * H)) by simpa only [neg_mul] using hden))
        calc
          _ = (B * ((1 - Real.exp (-2 * μ * H)) / 2)) *
              (Real.exp (-(k * (H - p.2))) * Real.exp (k * H)) := by rw [hfactor, one_mul, hex]
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs' (by positivity)
  have hfac : Real.exp (-(k * (H - p.2))) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have hh : 0 ≤ H - p.2 := sub_nonneg.mpr (hy.2.trans hR)
    exact neg_nonpos.mpr (mul_nonneg hk.le hh))
  have hratio : Real.exp (k * p.2) / Real.sinh (k * H) ≤ B :=
    he.trans (by simpa using mul_le_mul_of_nonneg_left hfac hB.le)
  have bound (w z : ℝ) (hw : ‖w‖ ≤ 1) (hz : ‖z‖ ≤ Real.exp (k * p.2)) :
      ‖c * w * z / Real.sinh (k * H)‖ ≤ ‖c‖ * (Real.exp (k * p.2) / Real.sinh (k * H)) := by
    rw [norm_div, norm_mul, norm_mul, Real.norm_of_nonneg hs.le]
    apply (div_le_iff₀ hs).mpr
    rw [mul_assoc ‖c‖ (Real.exp (k * p.2) / Real.sinh (k * H)), div_mul_cancel₀ _ hs.ne']
    calc
      _ ≤ (‖c‖ * 1) * Real.exp (k * p.2) := by gcongr
      _ = _ := by ring
  have hC : ‖Real.cosh (k * p.2)‖ ≤ Real.exp (k * p.2) :=
    (Real.norm_of_nonneg (Real.cosh_pos _).le).trans_le hcosh
  have hS : ‖Real.sinh (k * p.2)‖ ≤ Real.exp (k * p.2) :=
    (Real.norm_of_nonneg hsinh0).trans_le hsinh
  have hcos : ‖Real.cos (k * p.1)‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have hsin : ‖Real.sin (k * p.1)‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  have hyb := bound _ _ hcos hS
  have hxb := bound _ _ hsin hC
  have hfb := bound _ _ hcos hC
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [v, mul_comm k (Real.sinh (k * H)), ← div_div, norm_div, Real.norm_of_nonneg hk.le]
    calc
      _ ≤ (‖c‖ * B) / k := by gcongr; exact hfb.trans (mul_le_mul_of_nonneg_left hratio (norm_nonneg _))
      _ ≤ (B / μ) * ‖c‖ := calc
        _ ≤ (‖c‖ * B) / μ := div_le_div_of_nonneg_left (by positivity) hμ hkμ
        _ = _ := by ring
  · rw [vx, neg_mul, neg_mul, neg_div, norm_neg]
    exact hxb.trans (by rw [mul_comm B]; gcongr)
  · rw [vy]
    exact hyb.trans (by rw [mul_comm B]; gcongr)
  · intro hR'
    have hδ : 0 < H - R := sub_pos.mpr hR'
    have hK : k * Real.exp (-(k * (H - p.2))) ≤ 1 / (H - R) := by
      have hprod : k * (H - R) ≤ k * (H - p.2) := by gcongr; exact hy.2
      have hle : k * (H - R) ≤ Real.exp (k * (H - p.2)) := by
        linarith [Real.add_one_le_exp (k * (H - p.2))]
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hδ, one_mul]
      exact hle
    have hh : k * (Real.exp (k * p.2) / Real.sinh (k * H)) ≤ B / (H - R) := by
      calc
        _ ≤ k * (B * Real.exp (-(k * (H - p.2)))) := mul_le_mul_of_nonneg_left he hk.le
        _ = B * (k * Real.exp (-(k * (H - p.2)))) := by ring
        _ ≤ _ := by rw [div_eq_mul_one_div]; gcongr
    constructor
    · rw [vxx, show -k * c * Real.cos (k * p.1) * Real.cosh (k * p.2) / Real.sinh (k * H) =
        -k * (c * Real.cos (k * p.1) * Real.cosh (k * p.2) / Real.sinh (k * H)) by ring,
        norm_mul, norm_neg, Real.norm_of_nonneg hk.le]
      calc
        _ ≤ k * (‖c‖ * (Real.exp (k * p.2) / Real.sinh (k * H))) := by gcongr
        _ = (k * (Real.exp (k * p.2) / Real.sinh (k * H))) * ‖c‖ := by ring
        _ ≤ _ := by gcongr
    · rw [vxy, show -k * c * Real.sin (k * p.1) * Real.sinh (k * p.2) / Real.sinh (k * H) =
        -k * (c * Real.sin (k * p.1) * Real.sinh (k * p.2) / Real.sinh (k * H)) by ring,
        norm_mul, norm_neg, Real.norm_of_nonneg hk.le]
      calc
        _ ≤ k * (‖c‖ * (Real.exp (k * p.2) / Real.sinh (k * H))) := by gcongr; exact bound _ _ hsin hS
        _ = (k * (Real.exp (k * p.2) / Real.sinh (k * H))) * ‖c‖ := by ring
        _ ≤ _ := by gcongr


private theorem extend_flux {L H : ℝ} (hL : 0 < L) (hH : 0 < H) (q : ℝ → ℝ)
    (ha : Summable (fun n => ‖coefficient L q n‖))
    (hq : ∀ x ∈ Icc 0 L, HasSum (fun n => coefficient L q n * Real.cos (frequency L n * x)) (q x))
    (C : ℝ) :
    ∃ T : PlateField L H, T.f = (fun p => C + extension L H q p) ∧
      Plate (coefficient L q 0) T ∧ ∀ x ∈ Icc 0 L, T.dy (x, H) = q x := by
  let μ := Real.pi / L
  let B := 2 / (1 - Real.exp (-2 * μ * H))
  let a := coefficient L q
  let k := frequency L
  let f n := v H (k n) (a n)
  let X n := vx H (k n) (a n)
  let Y n := vy H (k n) (a n)
  let XX n := vxx H (k n) (a n)
  let XY n := vxy H (k n) (a n)
  have hconv (R : ℝ) : Convex ℝ (rectangle L R) := (convex_Icc _ _).prod (convex_Icc _ _)
  have bounds {R : ℝ} (hR : R ≤ H) (n : ℤ) (p : Point) (hp : p ∈ rectangle L R) :
      ‖f n p‖ ≤ B / μ * ‖a n‖ ∧ ‖X n p‖ ≤ B * ‖a n‖ ∧ ‖Y n p‖ ≤ B * ‖a n‖ ∧
      (R < H → ‖XX n p‖ ≤ B / (H - R) * ‖a n‖ ∧ ‖XY n p‖ ≤ B / (H - R) * ‖a n‖) :=
    mode_bounds hL hH hR n (a n) p hp.2
  have hf (p : Point) (hp : p ∈ rectangle L H) : Summable (fun n => f n p) :=
    (ha.mul_left (B / μ)).of_norm_bounded (fun n => (bounds le_rfl n p hp).1)
  have hX (p : Point) (hp : p ∈ rectangle L H) : Summable (fun n => X n p) :=
    (ha.mul_left B).of_norm_bounded (fun n => (bounds le_rfl n p hp).2.1)
  have hY (p : Point) (hp : p ∈ rectangle L H) : Summable (fun n => Y n p) :=
    (ha.mul_left B).of_norm_bounded (fun n => (bounds le_rfl n p hp).2.2.1)
  have hmodes (n : ℤ) (p : Point) :
      HasFDerivAt (f n) (linearPart (X n p) (Y n p)) p ∧
      HasFDerivAt (X n) (linearPart (XX n p) (XY n p)) p ∧
      HasFDerivAt (Y n) (linearPart (XY n p) (-XX n p)) p :=
    mode_derivatives hH (freq_nonneg hL n) p
  have hcf' {g : ℤ → Point → ℝ} {K : ℝ} (hg : ∀ n, Continuous (g n))
      (hgB : ∀ n p, p ∈ rectangle L H → ‖g n p‖ ≤ K * ‖a n‖) :
      ContinuousOn (fun p => ∑' n, g n p) (rectangle L H) := by
    intro p hp
    exact tendsto_tsum_of_dominated_convergence (ha.mul_left K)
      (fun n => (hg n).continuousAt.continuousWithinAt)
      ((eventually_mem_nhdsWithin : ∀ᶠ p in 𝓝[rectangle L H] p, p ∈ rectangle L H).mono
        (fun p hp n => hgB n p hp))
  have hcf := hcf' (fun n => continuous_iff_continuousAt.mpr fun p => (hmodes n p).1.continuousAt) (fun n p hp => (bounds le_rfl n p hp).1)
  have hcX := hcf' (fun n => continuous_iff_continuousAt.mpr fun p => (hmodes n p).2.1.continuousAt) (fun n p hp => (bounds le_rfl n p hp).2.1)
  have hcY := hcf' (fun n => continuous_iff_continuousAt.mpr fun p => (hmodes n p).2.2.continuousAt) (fun n p hp => (bounds le_rfl n p hp).2.2.1)
  have hs (p : Point) (hp : p ∈ rectangle L H) :
      HasFDerivWithinAt (fun p => ∑' n, f n p)
        (linearPart (∑' n, X n p) (∑' n, Y n p)) (rectangle L H) p :=
    series_derivative (hconv H) hp (ha.mul_left (2 * B)) hf
      (fun n p _ => (hmodes n p).1.hasFDerivWithinAt) (fun n p hp => by
        linarith [(bounds le_rfl n p hp).2.1, (bounds le_rfl n p hp).2.2.1])
  have hs2 (p : Point) (hp : p ∈ interiorRect L H) :
      HasFDerivAt (fun p => ∑' n, X n p)
        (linearPart (∑' n, XX n p) (∑' n, XY n p)) p ∧
      HasFDerivAt (fun p => ∑' n, Y n p)
        (linearPart (∑' n, XY n p) (∑' n, -XX n p)) p := by
    let R := (p.2 + H) / 2
    have hpR : p.2 < R := by dsimp [R]; linarith [hp.2.2]
    have hRH : R < H := by dsimp [R]; linarith [hp.2.2]
    have hpN : rectangle L R ∈ 𝓝 p :=
      prod_mem_nhds (Icc_mem_nhds hp.1.1 hp.1.2) (Icc_mem_nhds hp.2.1 hpR)
    have hp' : p ∈ rectangle L R := ⟨Ioo_subset_Icc_self hp.1, hp.2.1.le, hpR.le⟩
    have hsub : rectangle L R ⊆ rectangle L H := fun _ h => ⟨h.1, h.2.1, h.2.2.trans hRH.le⟩
    constructor
    · exact (series_derivative (hconv R) hp' (ha.mul_left (2 * (B / (H - R))))
        (fun z hz => hX z (hsub hz)) (fun n z _ => (hmodes n z).2.1.hasFDerivWithinAt)
        (fun n z hz => by linarith [((bounds hRH.le n z hz).2.2.2 hRH).1,
          ((bounds hRH.le n z hz).2.2.2 hRH).2])).hasFDerivAt hpN
    · exact (series_derivative (hconv R) hp' (ha.mul_left (2 * (B / (H - R))))
        (fun z hz => hY z (hsub hz)) (fun n z _ => (hmodes n z).2.2.hasFDerivWithinAt)
        (fun n z hz => by rw [norm_neg]; linarith [((bounds hRH.le n z hz).2.2.2 hRH).1,
          ((bounds hRH.le n z hz).2.2.2 hRH).2])).hasFDerivAt hpN
  let T : PlateField L H := {
    f := fun p => C + (a 0 * p.2 + ∑' n, f n p)
    dx := fun p => ∑' n, X n p
    dy := fun p => a 0 + ∑' n, Y n p
    cf := (continuousOn_const.add ((continuous_snd.continuousOn.const_mul _).add hcf))
    cx := hcX
    cy := continuousOn_const.add hcY
    grad := fun p hp => by
      have hlin := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p)).const_smul (a 0)
      have h := (hlin.hasFDerivWithinAt.add (hs p hp)).const_add C
      have hm : a 0 • ContinuousLinearMap.snd ℝ ℝ ℝ + linearPart (∑' n, X n p) (∑' n, Y n p) =
          (∑' n, X n p) • ContinuousLinearMap.fst ℝ ℝ ℝ + (a 0 + ∑' n, Y n p) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        simp only [linearPart, add_smul]
        abel
      rw [hm] at h
      exact h
    gradX := fun p => linearPart (∑' n, XX n p) (∑' n, XY n p)
    gradY := fun p => linearPart (∑' n, XY n p) (∑' n, -XX n p)
    derivX := fun p hp => (hs2 p hp).1
    derivY := fun p hp => (hs2 p hp).2.const_add _
    harmonic := fun p _ => by simp [linearPart_apply, tsum_neg] }
  refine ⟨T, rfl, ⟨?_, ?_⟩, ?_⟩
  · intro y _
    constructor
    · simp [T, X, vx]
    · have hsin (n : ℤ) : Real.sin (k n * L) = 0 := by
        rw [show k n * L = (n.natAbs : ℝ) * Real.pi by
          dsimp [k, frequency]; field_simp]
        exact Real.sin_nat_mul_pi _
      simp [T, X, vx, hsin]
  · intro x _
    simp [T, Y, vy, a]
  · intro x hx
    have hvy (n : ℤ) : Y n (x, H) =
        if n = 0 then 0 else a n * Real.cos (k n * x) := by
      split_ifs with hn
      · simp [Y, vy, k, hn, frequency]
      · have hk := (div_pos Real.pi_pos hL).trans_le (freq_base_le hL hn)
        simp only [Y, vy, Prod.fst, Prod.snd]
        exact mul_div_cancel_right₀ _ (Real.sinh_pos_iff.mpr (mul_pos hk hH)).ne'
    change a 0 + (∑' n, Y n (x, H)) = _
    simp_rw [hvy]
    conv_lhs => rw [← show a 0 * Real.cos (k 0 * x) = a 0 by simp [k, frequency] ]
    rw [← (hq x hx).summable.tsum_eq_add_tsum_ite 0, (hq x hx).tsum_eq]


/-- Green's identity for the difference of two fields with equal normal derivatives. -/
private theorem neumann_unique {L H γ : ℝ} (hL : 0 < L) (hH : 0 < H)
    (T U : PlateField L H) (hT : Plate γ T) (hU : Plate γ U)
    (hq : ∀ x ∈ Icc 0 L, T.dy (x, H) = U.dy (x, H)) :
    ∀ p ∈ rectangle L H, T.f p - U.f p = T.f (0, H) - U.f (0, H) := by
  classical
  let F := fun p => T.f p - U.f p
  let X := fun p => T.dx p - U.dx p
  let Y := fun p => T.dy p - U.dy p
  let S := rectangle L H
  let O := interiorRect L H
  have hOS : O ⊆ S := fun p hp => ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hopen : IsOpen O := isOpen_Ioo.prod isOpen_Ioo
  have hcF : ContinuousOn F S := T.cf.sub U.cf
  have hcX : ContinuousOn X S := T.cx.sub U.cx
  have hcY : ContinuousOn Y S := T.cy.sub U.cy
  have hgrad (p : Point) (hp : p ∈ S) : HasFDerivWithinAt F (linearPart (X p) (Y p)) S p := by
    have hh := (T.grad p hp).sub (U.grad p hp)
    change HasFDerivWithinAt F (linearPart (T.dx p) (T.dy p) - linearPart (U.dx p) (U.dy p)) S p at hh
    have he : linearPart (T.dx p) (T.dy p) - linearPart (U.dx p) (U.dy p) = linearPart (X p) (Y p) := by
      apply ContinuousLinearMap.ext
      intro z
      simp [linearPart_apply, X, Y]
      ring
    rwa [he] at hh
  let A (p : Point) := if p ∈ O then T.gradX p - U.gradX p else 0
  let B (p : Point) := if p ∈ O then T.gradY p - U.gradY p else 0
  let FX (p : Point) : Point →L[ℝ] ℝ := F p • A p + X p • linearPart (X p) (Y p)
  let FY (p : Point) : Point →L[ℝ] ℝ := F p • B p + Y p • linearPart (X p) (Y p)
  have hdiv : (fun p => FX p (1, 0) + FY p (0, 1)) = fun p => X p ^ 2 + Y p ^ 2 := by
    funext p
    by_cases hp : p ∈ O
    · have h1 := T.harmonic p hp
      have h2 := U.harmonic p hp
      simp [FX, FY, A, B, hp, linearPart_apply]
      linear_combination F p * (h1 - h2)
    · simp [FX, FY, A, B, hp, linearPart_apply, pow_two]
  have hdx (p : Point) (hp : p ∈ O) : HasFDerivAt (fun p => F p * X p) (FX p) p := by
    have hd : HasFDerivAt X (A p) p := by
      change HasFDerivAt X (if p ∈ O then T.gradX p - U.gradX p else 0) p
      rw [if_pos hp]
      exact (T.derivX p hp).sub (U.derivX p hp)
    exact ((hgrad p (hOS hp)).hasFDerivAt (mem_of_superset (hopen.mem_nhds hp) hOS)).mul hd
  have hdy (p : Point) (hp : p ∈ O) : HasFDerivAt (fun p => F p * Y p) (FY p) p := by
    have hd : HasFDerivAt Y (B p) p := by
      change HasFDerivAt Y (if p ∈ O then T.gradY p - U.gradY p else 0) p
      rw [if_pos hp]
      exact (T.derivY p hp).sub (U.derivY p hp)
    exact ((hgrad p (hOS hp)).hasFDerivAt (mem_of_superset (hopen.mem_nhds hp) hOS)).mul hd
  have hce : ContinuousOn (fun p => X p ^ 2 + Y p ^ 2) S := (hcX.pow _).add (hcY.pow _)
  have hie : IntegrableOn (fun p => X p ^ 2 + Y p ^ 2) S volume :=
    hce.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hrect : Icc ((0 : ℝ), (0 : ℝ)) (L, H) = S := by
    simp only [S, rectangle, Icc_prod_Icc]
  have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le (fun p => F p * X p)
    (fun p => F p * Y p) FX FY (0, 0) (L, H) ⟨hL.le, hH.le⟩
    (by rw [hrect]; exact hcF.mul hcX) (by rw [hrect]; exact hcF.mul hcY)
    hdx hdy (by rwa [hdiv, hrect])
  have hY (y : ℝ) (hy : y = 0 ∨ y = H) : (∫ x in 0..L, F (x, y) * Y (x, y)) = 0 := by
    calc
      _ = ∫ _ in 0..L, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hL.le] at hx
        rcases hy with rfl | rfl
        · simp [Y, hT.2 x hx, hU.2 x hx]
        · simp [Y, hq x hx]
      _ = _ := intervalIntegral.integral_zero
  have hX (x : ℝ) (hx : x = 0 ∨ x = L) : (∫ y in 0..H, F (x, y) * X (x, y)) = 0 := by
    calc
      _ = ∫ _ in 0..H, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le hH.le] at hy
        rcases hx with rfl | rfl
        · simp [X, (hT.1 y hy).1, (hU.1 y hy).1]
        · simp [X, (hT.1 y hy).2, (hU.1 y hy).2]
      _ = _ := intervalIntegral.integral_zero
  simp only [hdiv, hrect, hY 0 (Or.inl rfl), hY H (Or.inr rfl),
    hX 0 (Or.inl rfl), hX L (Or.inr rfl), sub_self, add_zero, sub_zero] at h
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun p => by positivity) hie).mp h
  have hclose : closure O = S := by
    dsimp [O, interiorRect, S, rectangle]
    rw [closure_prod_eq, closure_Ioo (Ne.symm hL.ne'), closure_Ioo (Ne.symm hH.ne')]
  have hpoint : EqOn (fun p => X p ^ 2 + Y p ^ 2) 0 S := by
    apply Measure.eqOn_of_ae_eq hae hce continuousOn_const
    have hi : interior S = O := by
      dsimp [S, O, rectangle, interiorRect]
      rw [interior_prod_eq, interior_Icc, interior_Icc]
    simpa only [hi, hclose] using (Subset.rfl : S ⊆ S)
  have hzero (p : Point) (hp : p ∈ S) : HasFDerivWithinAt F (0 : Point →L[ℝ] ℝ) S p := by
    have hz := hpoint hp
    change X p ^ 2 + Y p ^ 2 = 0 at hz
    have hx : X p = 0 := by nlinarith [sq_nonneg (Y p)]
    have hy : Y p = 0 := by nlinarith [sq_nonneg (X p)]
    simpa [hx, hy, linearPart] using hgrad p hp
  intro p hp
  have hconv : Convex ℝ S := (convex_Icc _ _).prod (convex_Icc _ _)
  have hh : ‖F p - F (0, H)‖ ≤ 0 := by
    simpa only [zero_mul] using hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hzero
      (C := 0) (fun _ _ => norm_zero.le) (show (0, H) ∈ S from ⟨⟨le_rfl, hL.le⟩, hH.le, le_rfl⟩) hp
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))

private theorem coefficient_zero (L : ℝ) (q : ℝ → ℝ) :
    coefficient L q 0 = (1 / L) * ∫ x in 0..L, q x := by
  simp [coefficient, frequency]

end OMA.S_mo_365922

open OMA.S_mo_365922 in
theorem OMA.solution : type_of% @OMA.S_mo_365922.main := by
  intro L H α ζ γ ti hL hH _ hζ _ _
  have h0 : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hlast : L ∈ Icc 0 L := ⟨hL.le, le_rfl⟩
  refine ⟨eliminated_iff hL hH.le, ?_, ?_, ?_⟩
  · intro T t hT
    let q := fun x => T.dy (x, H)
    have hreg := top_flux_regular hH.le T t hT
    rcases hreg with ⟨d, hd, hder⟩
    obtain ⟨ha, hq⟩ := flux_fourier hL q d hd hder
    have hm : coefficient L q 0 = γ := by
      rw [coefficient_zero, flux_balance hL.le hH.le T hT.1]
      field_simp
    obtain ⟨U, hf, hU, hUtop⟩ := extend_flux hL hH q ha hq 0
    rw [hm] at hU
    have he := neumann_unique hL hH T U hT.1 hU (fun x hx => (hUtop x hx).symm)
    have ht := flux_fluid hL hH.le hζ.ne' T t hT
    have hTin : T.f (0, H) = ti + q 0 / ζ := by
      have h := (hT.2.2 0 h0).2
      rw [hT.2.1] at h
      dsimp [q]
      field_simp
      linarith
    have hrec : EqOn T.f (reconstructed L H ζ ti q) (rectangle L H) := by
      intro p hp
      have h := he p hp
      rw [hf, hTin] at h
      dsimp [reconstructed] at *
      linarith
    refine ⟨⟨⟨d, hd, hder⟩, hm, ?_⟩, hrec, ht⟩
    intro x hx
    have hb := (hT.2.2 x hx).2
    rw [ht hx, hrec (show (x, H) ∈ rectangle L H from ⟨hx, hH.le, le_rfl⟩)] at hb
    change q x = _ at hb
    dsimp [fluxFluid, reconstructed] at hb
    field_simp at hb
    field_simp
    nlinarith
  · intro q hq
    obtain ⟨d, hd, hder⟩ := hq.1
    obtain ⟨ha, hs⟩ := flux_fourier hL q d hd hder
    let C := ti + q 0 / ζ - extension L H q (0, H)
    obtain ⟨T, hf, hT, htop⟩ := extend_flux hL hH q ha hs C
    have htF : EqOn T.f (reconstructed L H ζ ti q) (rectangle L H) := by
      intro p hp
      rw [hf]
      dsimp [C, reconstructed]
      ring
    rw [hq.2.1] at hT
    refine ⟨T, htF, htop, hT, by simp [fluxFluid], ?_⟩
    intro x hx
    have hc : ContinuousOn q (Icc 0 L) := fun x hx => (hder x hx).continuousWithinAt
    have hRobin : q x = ζ * (T.f (x, H) - fluxFluid α ζ ti q x) := by
      rw [htF (show (x, H) ∈ rectangle L H from ⟨hx, hH.le, le_rfl⟩)]
      dsimp [reconstructed, fluxFluid]
      have h := hq.2.2 x hx
      field_simp
      nlinarith
    refine ⟨(((integral_derivative hL.le hx hc).const_mul (α / ζ)).const_add ti).congr_deriv ?_,
      (htop x hx).trans hRobin⟩
    rw [hRobin]
    field_simp
  · intro T t hT
    rw [flux_fluid hL hH.le hζ.ne' T t hT hlast, fluxFluid, flux_balance hL.le hH.le T hT.1]
    ring
