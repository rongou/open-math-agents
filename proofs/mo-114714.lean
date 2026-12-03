import OMAStatements.S_mo_114714

open Complex MeasureTheory Set Filter Asymptotics TopologicalSpace ComplexConjugate
open scoped Topology Interval Real

noncomputable section

namespace OMA.S_mo_114714

/-- The second Bernoulli polynomial as a function on `ℝ`. -/
def B2 (u : ℝ) : ℝ := bernoulliFun 2 u

/-- The periodic second Bernoulli function `B₂({x})`, as a complex-valued function. -/
def B2fract (x : ℝ) : ℂ := (bernoulliFun 2 (Int.fract x) : ℂ)

/-- The function whose Mellin transform is the Euler–Maclaurin remainder integral. -/
def fMellin : ℝ → ℂ := fun x => if 1 < x then B2fract x * (x : ℂ)⁻¹ else 0

/-- The Euler–Maclaurin remainder integral `∫_{1}^{∞} B₂({x}) x^{-s-2} dx`, defined as a
Mellin transform so that its analyticity is easy to prove. -/
def I0 (s : ℂ) : ℂ := mellin fMellin (-s)

/-- The derivative factor `F'` for `F(x) = x^{-s}`. -/
def Fp (s : ℂ) (x : ℝ) : ℂ := -s * (x : ℂ) ^ (-s - 1)

/-- The second derivative factor `F''` for `F(x) = x^{-s}`. -/
def Fpp (s : ℂ) (x : ℝ) : ℂ := s * (s + 1) * (x : ℂ) ^ (-s - 2)

/-- The main expression `F(x) = x^{-s}`. -/
def F (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (-s)

lemma B2fract_eq_shift (n : ℕ) {x : ℝ} (hx : x ∈ Icc (n : ℝ) (n + 1)) :
    B2fract x = (bernoulliFun 2 (x - n) : ℂ) := by
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · have hmem : x ∈ Ico (n : ℝ) (n + 1) := ⟨hx.1, hlt⟩
    have hfloor : ⌊x⌋ = (n : ℤ) := by
      apply Int.floor_eq_on_Ico (n : ℤ) x
      simpa using hmem
    rw [B2fract, ← Int.self_sub_floor, hfloor]
    norm_cast
  · have hcast : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by norm_cast
    rw [B2fract, hcast, Int.fract_natCast]
    have hsub : ((n + 1 : ℕ) : ℝ) - n = 1 := by simp
    rw [hsub]
    exact congrArg _ (bernoulliFun_endpoints_eq_of_ne_one (k := 2) (by norm_num)).symm

lemma continuousOn_cpow_ofReal (r : ℂ) {t : Set ℝ} (ht : ∀ x ∈ t, x ≠ 0) :
    ContinuousOn (fun x : ℝ => (x : ℂ) ^ r) t :=
  continuousOn_of_forall_continuousAt fun x hx =>
    Complex.continuousAt_ofReal_cpow_const x r (Or.inr (ht x hx))

lemma continuousOn_F (s : ℂ) {t : Set ℝ} (ht : ∀ x ∈ t, x ≠ 0) :
    ContinuousOn (F s) t := by
  unfold F; exact continuousOn_cpow_ofReal _ ht

lemma continuousOn_Fp (s : ℂ) {t : Set ℝ} (ht : ∀ x ∈ t, x ≠ 0) :
    ContinuousOn (Fp s) t := by
  unfold Fp; exact continuousOn_const.mul (continuousOn_cpow_ofReal _ ht)

lemma continuousOn_Fpp (s : ℂ) {t : Set ℝ} (ht : ∀ x ∈ t, x ≠ 0) :
    ContinuousOn (Fpp s) t := by
  unfold Fpp; exact continuousOn_const.mul (continuousOn_cpow_ofReal _ ht)

lemma B2fract_bound (x : ℝ) : ‖B2fract x‖ ≤ (1 / 6 : ℝ) := by
  rw [B2fract, Complex.norm_real, Real.norm_eq_abs, bernoulliFun_two]
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have h2 := sq_nonneg (Int.fract x - 1 / 2)
  have h3 := mul_nonneg h0 (sub_nonneg.mpr h1.le)
  apply abs_le.mpr
  constructor <;> nlinarith

lemma measurable_B2fract : Measurable B2fract := by
  exact measurable_ofReal.comp ((continuous_bernoulliFun 2).measurable.comp measurable_fract)

lemma measurable_fMellin : Measurable fMellin := by
  unfold fMellin
  exact Measurable.ite measurableSet_Ioi
    (measurable_B2fract.mul measurable_ofReal.inv) measurable_const

lemma fMellin_norm_le (x : ℝ) : ‖fMellin x‖ ≤ (1 / 6 : ℝ) := by
  by_cases h1 : 1 < x
  · have hxpos : 0 < x := zero_lt_one.trans h1
    have hinv : ‖(x : ℂ)⁻¹‖ ≤ 1 := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxpos]
      exact inv_le_one_of_one_le₀ h1.le
    simp only [fMellin, if_true, h1]
    rw [norm_mul]
    calc
      ‖B2fract x‖ * ‖(x : ℂ)⁻¹‖ ≤ (1 / 6 : ℝ) * ‖(x : ℂ)⁻¹‖ :=
        mul_le_mul_of_nonneg_right (B2fract_bound x) (norm_nonneg _)
      _ ≤ (1 / 6 : ℝ) * 1 := mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = 1 / 6 := mul_one _
  · simp [fMellin, h1]

lemma fMellin_bigO_top : fMellin =O[atTop] (fun x : ℝ => x ^ (-1 : ℝ)) := by
  apply IsBigO.of_bound (1 / 6)
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hxpos : 0 < x := zero_lt_one.trans hx
  simp only [fMellin, if_true, hx]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxpos,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hxpos.le _), Real.rpow_neg_one]
  exact mul_le_mul_of_nonneg_right (B2fract_bound x) (inv_nonneg.mpr hxpos.le)

lemma fMellin_bigO_zero (b : ℝ) : fMellin =O[𝓝[>] 0] (fun x : ℝ => x ^ (-b)) := by
  have h : fMellin =ᶠ[𝓝[>] 0] 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    simp [fMellin, not_lt.mpr hx.2.le]
  exact h.isBigO.trans (isBigO_zero _ _)

lemma fMellin_locallyIntegrable : LocallyIntegrableOn fMellin (Ioi 0) := by
  intro x hx
  have hx0 : 0 < x := hx
  refine ⟨Ioo (x / 2) (2 * x), ?_, ?_⟩
  · exact mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  · exact IntegrableOn.of_bound measure_Ioo_lt_top measurable_fMellin.aestronglyMeasurable
      (1 / 6) (ae_of_all _ fMellin_norm_le)

lemma I0_differentiableAt {s : ℂ} (hs : -1 < s.re) : DifferentiableAt ℂ I0 s := by
  have hw : DifferentiableAt ℂ (mellin fMellin) (-s) := by
    apply mellin_differentiableAt_of_isBigO_rpow (a := 1) (b := -s.re - 1)
      fMellin_locallyIntegrable fMellin_bigO_top _ (fMellin_bigO_zero _) _
    · dsimp; linarith
    · dsimp; linarith
  unfold I0
  exact hw.comp s differentiableAt_id.neg

lemma I0_eq_integral {s : ℂ} (_hs : -1 < s.re) :
    I0 s = ∫ x in Ioi (1 : ℝ), B2fract x * (x : ℂ) ^ (-s - 2) := by
  unfold I0 mellin
  trans ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (-s - 1) • fMellin x
  · apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioi_subset_Ioi zero_le_one)
    intro x hx
    have h1 : ¬ 1 < x := by simpa using hx.2
    simp [fMellin, h1]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
    have h1 : 1 < x := hx
    dsimp [fMellin]
    rw [if_pos h1]
    show (x : ℂ) ^ (-s - 1) * (B2fract x * (x : ℂ)⁻¹) = B2fract x * (x : ℂ) ^ (-s - 2)
    calc
      (x : ℂ) ^ (-s - 1) * (B2fract x * (x : ℂ)⁻¹)
          = B2fract x * ((x : ℂ) ^ (-s - 1) * (x : ℂ)⁻¹) := by ring
      _ = B2fract x * ((x : ℂ) ^ (-s - 1) * (x : ℂ) ^ (-1 : ℂ)) := by rw [cpow_neg_one]
      _ = B2fract x * (x : ℂ) ^ (-s - 2) := by
            rw [← cpow_add _ _ hxC]
            congr 2
            ring

lemma integrableOn_Fpp {s : ℂ} (hs : -1 < s.re) :
    IntegrableOn (Fpp s) (Ioi (1 : ℝ)) := by
  show Integrable (Fpp s) (volume.restrict (Ioi (1 : ℝ)))
  apply Integrable.mono' (g := fun x : ℝ => ‖s * (s + 1)‖ * x ^ (-s.re - 2))
  · exact (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
  · exact (continuousOn_Fpp s (fun x hx => ne_of_gt (zero_lt_one.trans hx))).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hexp : (-s - 2 : ℂ).re = -s.re - 2 := by simp
    have hnorm : ‖Fpp s x‖ = ‖s * (s + 1)‖ * x ^ (-s.re - 2) := by
      dsimp [Fpp]
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx0, hexp]
    exact le_of_eq hnorm

lemma integrableOn_B2fract_mul {s : ℂ} {t : Set ℝ} (hF : IntegrableOn (Fpp s) t) :
    IntegrableOn (fun x => B2fract x * Fpp s x) t := by
  exact hF.bdd_mul measurable_B2fract.aestronglyMeasurable
    (ae_of_all _ B2fract_bound)

lemma integrableOn_xpow {s : ℂ} (hs : -1 < s.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s - 2)) (Ioi (1 : ℝ)) := by
  show Integrable (fun x : ℝ => (x : ℂ) ^ (-s - 2)) (volume.restrict (Ioi (1 : ℝ)))
  apply Integrable.mono' (g := fun x : ℝ => x ^ (-s.re - 2))
  · exact integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  · exact (continuousOn_cpow_ofReal _ (fun x hx => ne_of_gt (zero_lt_one.trans hx))).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hexp : (-s - 2 : ℂ).re = -s.re - 2 := by simp
    exact le_of_eq (norm_cpow_eq_rpow_re_of_pos hx0 _ |>.trans (by rw [hexp]))

lemma I0_norm_le {s : ℂ} (hs : -1 < s.re) :
    ‖I0 s‖ ≤ (1 / 6 : ℝ) * (1 / (s.re + 1)) := by
  rw [I0_eq_integral hs]
  have hprod : IntegrableOn (fun x : ℝ => B2fract x * (x : ℂ) ^ (-s - 2)) (Ioi (1 : ℝ)) :=
    (integrableOn_xpow hs).bdd_mul measurable_B2fract.aestronglyMeasurable
      (ae_of_all _ B2fract_bound)
  have hgint : IntegrableOn (fun x : ℝ => (1 / 6 : ℝ) * x ^ (-s.re - 2)) (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
  have hexp : (-s - 2 : ℂ).re = -s.re - 2 := by simp
  calc
    ‖∫ x in Ioi (1 : ℝ), B2fract x * (x : ℂ) ^ (-s - 2)‖
        ≤ ∫ x in Ioi (1 : ℝ), ‖B2fract x * (x : ℂ) ^ (-s - 2)‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioi (1 : ℝ), (1 / 6 : ℝ) * x ^ (-s.re - 2) := by
          apply setIntegral_mono_on hprod.norm hgint measurableSet_Ioi
          intro x hx
          have hx0 : 0 < x := zero_lt_one.trans hx
          rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx0, hexp]
          exact mul_le_mul_of_nonneg_right (B2fract_bound x) (Real.rpow_nonneg hx0.le _)
    _ = (1 / 6 : ℝ) * (1 / (s.re + 1)) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,
            Real.one_rpow]
          congr 1
          have hden : -s.re - 2 + 1 = -(s.re + 1) := by ring
          rw [hden]
          exact neg_div_neg_eq _ _

lemma intervalIntegrable_F {s : ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (F s) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_F
  intro x hx
  have hxI : x ∈ Icc a b := by simpa [uIcc_of_le hab] using hx
  exact ne_of_gt (ha.trans_le hxI.1)

lemma intervalIntegrable_B2fract_Fpp {s : ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x => B2fract x * Fpp s x) volume a b := by
  have hF : IntegrableOn (Fpp s) (Icc a b) :=
    (continuousOn_Fpp s (fun x hx => ne_of_gt (ha.trans_le hx.1))).integrableOn_Icc
  have hi := integrableOn_B2fract_mul hF
  have hi' : IntegrableOn (fun x => B2fract x * Fpp s x) [[a, b]] := by
    simpa [uIcc_of_le hab] using hi
  exact hi'.intervalIntegrable

/-- Euler–Maclaurin formula on one interval `[n, n+1]` with `1 ≤ n`. -/
lemma EM_interval {s : ℂ} (hs : 1 < s.re) {n : ℕ} (hn : 1 ≤ n) :
    ∫ x in (n : ℝ)..(n : ℝ) + 1, F s x =
      (F s n + F s ((n : ℝ) + 1)) / 2 - (Fp s ((n : ℝ) + 1) - Fp s n) / 12 +
        (1 / 2 : ℂ) * ∫ x in (n : ℝ)..(n : ℝ) + 1, B2fract x * Fpp s x := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hs1 : (-s - 1) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hab : (n : ℝ) ≤ n + 1 := by linarith
  have hpos : ∀ x ∈ [[(n : ℝ), n + 1]], 0 < x := by
    intro x hx
    have hxI : x ∈ Icc (n : ℝ) (n + 1) := by simpa [uIcc_of_le hab] using hx
    exact hnpos.trans_le hxI.1
  let u1 : ℝ → ℂ := fun x => (bernoulliFun 1 (x - n) : ℂ)
  let u2 : ℝ → ℂ := fun x => (bernoulliFun 2 (x - n) : ℂ) / 2
  have hu1 : ∀ x ∈ [[(n : ℝ), n + 1]], HasDerivAt u1 1 x := by
    intro x hx
    have h := (hasDerivAt_bernoulliFun 1 (x - n)).comp x ((hasDerivAt_id x).sub_const (n : ℝ))
    have h' := h.ofReal_comp
    simpa [u1, bernoulliFun_zero] using h'
  have hu2 : ∀ x ∈ [[(n : ℝ), n + 1]], HasDerivAt u2 (u1 x) x := by
    intro x hx
    have h := (hasDerivAt_bernoulliFun 2 (x - n)).comp x ((hasDerivAt_id x).sub_const (n : ℝ))
    have h' := h.ofReal_comp
    have h'' := h'.div_const (2 : ℂ)
    simpa [u2, u1] using h''
  have hF : ∀ x ∈ [[(n : ℝ), n + 1]], HasDerivAt (F s) (Fp s x) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt (hpos x hx)
    unfold F Fp
    exact hasDerivAt_ofReal_cpow_const hx0 (neg_ne_zero.mpr hs0)
  have hFp : ∀ x ∈ [[(n : ℝ), n + 1]], HasDerivAt (Fp s) (Fpp s x) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt (hpos x hx)
    unfold Fp Fpp
    have h := (hasDerivAt_ofReal_cpow_const hx0 (r := -s - 1) hs1).const_mul (-s)
    apply h.congr_deriv
    have hexp : (-s - 1 - 1 : ℂ) = -s - 2 := by ring
    rw [hexp]
    ring
  have hu1cont : Continuous u1 := by
    unfold u1
    exact continuous_ofReal.comp ((continuous_bernoulliFun 1).comp (continuous_sub_right _))
  have hu2cont : Continuous u2 := by
    unfold u2
    exact (continuous_ofReal.comp ((continuous_bernoulliFun 2).comp (continuous_sub_right _))).div_const _
  have hFi : IntervalIntegrable (F s) volume (n : ℝ) (n + 1) :=
    (continuousOn_F s (fun x hx => ne_of_gt (hpos x hx))).intervalIntegrable
  have hFpi : IntervalIntegrable (Fp s) volume (n : ℝ) (n + 1) :=
    (continuousOn_Fp s (fun x hx => ne_of_gt (hpos x hx))).intervalIntegrable
  have hFppi : IntervalIntegrable (Fpp s) volume (n : ℝ) (n + 1) :=
    (continuousOn_Fpp s (fun x hx => ne_of_gt (hpos x hx))).intervalIntegrable
  have hu1i : IntervalIntegrable u1 volume (n : ℝ) (n + 1) :=
    hu1cont.intervalIntegrable _ _
  have honei : IntervalIntegrable (fun _ : ℝ => (1 : ℂ)) volume (n : ℝ) (n + 1) :=
    continuous_const.intervalIntegrable _ _
  have IBP1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := u1) (v := F s) (u' := fun _ : ℝ => (1 : ℂ)) (v' := Fp s)
    hu1 hF honei hFpi
  have IBP2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := u2) (v := Fp s) (u' := u1) (v' := Fpp s)
    hu2 hFp hu1i hFppi
  have hu1a : u1 (n : ℝ) = -1 / 2 := by
    dsimp [u1]
    rw [sub_self, bernoulliFun_one]
    norm_num
  have hu1b : u1 ((n : ℝ) + 1) = 1 / 2 := by
    have hsub : (n : ℝ) + 1 - n = 1 := by ring
    dsimp [u1]
    rw [hsub, bernoulliFun_one]
    norm_num
  have hu2a : u2 (n : ℝ) = 1 / 12 := by
    dsimp [u2]
    rw [sub_self, bernoulliFun_two]
    norm_num
  have hu2b : u2 ((n : ℝ) + 1) = 1 / 12 := by
    have hsub : (n : ℝ) + 1 - n = 1 := by ring
    dsimp [u2]
    rw [hsub, bernoulliFun_two]
    norm_num
  rw [hu1a, hu1b] at IBP1
  simp only [one_mul] at IBP1
  rw [hu2a, hu2b] at IBP2
  have H1 : ∫ x in (n : ℝ)..n + 1, F s x =
      (F s n + F s (n + 1)) / 2 - ∫ x in (n : ℝ)..n + 1, u1 x * Fp s x := by
    linear_combination IBP1
  have H2 : ∫ x in (n : ℝ)..n + 1, u1 x * Fp s x =
      (Fp s (n + 1) - Fp s n) / 12 - ∫ x in (n : ℝ)..n + 1, u2 x * Fpp s x := by
    linear_combination IBP2
  have hJ : ∫ x in (n : ℝ)..n + 1, u2 x * Fpp s x =
      (1 / 2 : ℂ) * ∫ x in (n : ℝ)..n + 1, B2fract x * Fpp s x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    have hxI : x ∈ Icc (n : ℝ) (n + 1) := by simpa [uIcc_of_le hab] using hx
    have hshift := B2fract_eq_shift n hxI
    dsimp [u2]
    rw [← hshift]
    ring
  linear_combination H1 - H2 + hJ

/-- Finite Euler–Maclaurin formula. -/
lemma EM_finite {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℂ) ^ (-s) =
      (∫ x in (1 : ℝ)..(n + 1 : ℕ), F s x) +
        (F s 1 + F s (n + 1 : ℕ)) / 2 + (Fp s (n + 1 : ℕ) - Fp s 1) / 12 -
        (1 / 2 : ℂ) * (∫ x in (1 : ℝ)..(n + 1 : ℕ), B2fract x * Fpp s x) := by
  induction n with
  | zero =>
      norm_num [F, Fp]
  | succ n ih =>
      have hm : 1 ≤ n + 1 := by omega
      have h1le : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast hm
      have hle : ((n + 1 : ℕ) : ℝ) ≤ (n + 1 + 1 : ℕ) := by exact_mod_cast (by omega : n + 1 ≤ n + 1 + 1)
      have hmpos : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast (Nat.succ_pos n)
      have hcast : ((n + 1 + 1 : ℕ) : ℝ) = (n + 1 : ℕ) + 1 := by norm_cast
      have hFi1 := intervalIntegrable_F (s := s) (a := (1 : ℝ)) (b := (n + 1 : ℕ)) zero_lt_one h1le
      have hFi2 := intervalIntegrable_F (s := s) (a := (n + 1 : ℕ)) (b := (n + 1 + 1 : ℕ)) hmpos hle
      have hJi1 := intervalIntegrable_B2fract_Fpp (s := s) (a := (1 : ℝ)) (b := (n + 1 : ℕ)) zero_lt_one h1le
      have hJi2 := intervalIntegrable_B2fract_Fpp (s := s) (a := (n + 1 : ℕ)) (b := (n + 1 + 1 : ℕ)) hmpos hle
      have hinterval := EM_interval hs (n := n + 1) hm
      rw [← hcast] at hinterval
      have haddF := (intervalIntegral.integral_add_adjacent_intervals hFi1 hFi2).symm
      have haddJ := (intervalIntegral.integral_add_adjacent_intervals hJi1 hJi2).symm
      have hFcast : F s ((n + 1 + 1 : ℕ) : ℝ) = ((n + 1 + 1 : ℕ) : ℂ) ^ (-s) := by
        simp [F]
      rw [Finset.sum_range_succ, haddF, haddJ, hinterval]
      linear_combination ih - hFcast

/-- The Euler–Maclaurin formula for `ζ(s)`, valid for `1 < Re s`. -/
lemma EM_zeta {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = 1 / (s - 1) + 1 / 2 + s / 12 - (1 / 2 : ℂ) * (s * (s + 1) * I0 s) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  have h1ms : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hσ : 0 < s.re := zero_lt_one.trans hs
  have hfg : (fun k : ℕ => ((k + 1 : ℕ) : ℂ) ^ (-s)) =
      (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℂ) ^ s) := by
    funext k
    rw [cpow_neg, one_div]
  have hsumg : Summable (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℂ) ^ s) := by
    have h := (Complex.summable_one_div_nat_cpow.mpr hs)
    rw [← summable_nat_add_iff 1] at h
    exact h.congr (fun k => by norm_cast)
  have hsumf : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℂ) ^ (-s)) := hfg.symm ▸ hsumg
  have htsum : ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ (-s) = riemannZeta s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    apply tsum_congr
    intro k
    rw [cpow_neg, one_div]
    congr 1
    norm_cast
  have hSlim : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s)) := by
    have h := hsumf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    rwa [htsum] at h
  have hcasttop : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hFlim : Tendsto (fun n : ℕ => F s ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hnorm : ∀ x : ℝ, 0 < x → ‖F s x‖ = x ^ (-s.re) := by
      intro x hx
      have h := norm_cpow_eq_rpow_re_of_pos hx (-s)
      simpa [F] using h
    have hnorm' : ∀ n : ℕ, ‖F s ((n + 1 : ℕ) : ℝ)‖ = ((n + 1 : ℕ) : ℝ) ^ (-s.re) := fun n =>
      hnorm _ (by exact_mod_cast Nat.succ_pos n)
    simp only [hnorm']
    exact (tendsto_rpow_neg_atTop hσ).comp hcasttop
  have hFplim : Tendsto (fun n : ℕ => Fp s ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hexp : -s.re - 1 = -(s.re + 1) := by ring
    have hnorm : ∀ x : ℝ, 0 < x → ‖Fp s x‖ = ‖s‖ * x ^ (-(s.re + 1)) := by
      intro x hx
      have h := norm_cpow_eq_rpow_re_of_pos hx (-s - 1)
      have hre : (-s - 1).re = -(s.re + 1) := by rw [sub_re, neg_re, one_re]; ring
      rw [Fp, norm_mul, norm_neg, h, hre]
    have hnorm' : ∀ n : ℕ, ‖Fp s ((n + 1 : ℕ) : ℝ)‖ = ‖s‖ * ((n + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) :=
      fun n => hnorm _ (by exact_mod_cast Nat.succ_pos n)
    simp only [hnorm']
    have h := (tendsto_rpow_neg_atTop (by linarith : 0 < s.re + 1)).comp hcasttop
    simpa using h.const_mul ‖s‖
  have hIF : ∀ n : ℕ, (∫ x in (1 : ℝ)..((n + 1 : ℕ) : ℝ), F s x) =
      ((((n + 1 : ℕ) : ℝ) : ℂ) ^ (1 - s) - 1) / (1 - s) := by
    intro n
    have h1le : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hnotmem : (0 : ℝ) ∉ [[(1 : ℝ), (n + 1 : ℕ)]] := by
      rw [uIcc_of_le h1le]
      simp
    have h := integral_cpow (r := -s) (a := (1 : ℝ)) (b := ((n + 1 : ℕ) : ℝ))
      (Or.inr ⟨by
        intro h
        apply hs1
        have := congrArg Neg.neg h
        simpa using this, hnotmem⟩)
    rw [neg_add_eq_sub, ofReal_one, one_cpow] at h
    simpa [F] using h
  have hNpow : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hnorm : ∀ x : ℝ, 0 < x → ‖(x : ℂ) ^ (1 - s)‖ = x ^ (1 - s.re) := by
      intro x hx
      have h := norm_cpow_eq_rpow_re_of_pos hx (1 - s)
      simpa using h
    have hnorm' : ∀ n : ℕ, ‖(((n + 1 : ℕ) : ℝ) : ℂ) ^ (1 - s)‖ = ((n + 1 : ℕ) : ℝ) ^ (1 - s.re) :=
      fun n => hnorm _ (by exact_mod_cast Nat.succ_pos n)
    simp only [hnorm']
    have hexp : 1 - s.re = -(s.re - 1) := by ring
    rw [hexp]
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp hcasttop
  have hIFlim : Tendsto (fun n : ℕ => (∫ x in (1 : ℝ)..((n + 1 : ℕ) : ℝ), F s x))
      atTop (𝓝 (1 / (s - 1))) := by
    have h := ((hNpow.sub_const 1).div_const (1 - s))
    have hval : ((0 : ℂ) - 1) / (1 - s) = 1 / (s - 1) := by
      rw [zero_sub, neg_div, ← div_neg, neg_sub]
    rw [hval] at h
    exact h.congr (fun n => (hIF n).symm)
  have hhint : IntegrableOn (fun x : ℝ => B2fract x * (x : ℂ) ^ (-s - 2)) (Ioi (1 : ℝ)) :=
    (integrableOn_xpow (by linarith)).bdd_mul measurable_B2fract.aestronglyMeasurable
      (ae_of_all _ B2fract_bound)
  have hlimint := intervalIntegral_tendsto_integral_Ioi (μ := volume) 1 hhint hcasttop
  rw [← I0_eq_integral (by linarith)] at hlimint
  have hJ : ∀ n : ℕ, (∫ x in (1 : ℝ)..((n + 1 : ℕ) : ℝ), B2fract x * Fpp s x) =
      s * (s + 1) * ∫ x in (1 : ℝ)..((n + 1 : ℕ) : ℝ), B2fract x * (x : ℂ) ^ (-s - 2) := by
    intro n
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    dsimp [Fpp]
    ring
  have hJlim : Tendsto (fun n : ℕ => ∫ x in (1 : ℝ)..((n + 1 : ℕ) : ℝ), B2fract x * Fpp s x)
      atTop (𝓝 (s * (s + 1) * I0 s)) := by
    simp only [hJ]
    exact hlimint.const_mul _
  have hF1 : F s 1 = 1 := by simp [F]
  have hFp1 : Fp s 1 = -s := by simp [Fp]
  have hRHS : Tendsto (fun n : ℕ =>
      (∫ x in (1 : ℝ)..((n + 1 : ℕ) : ℝ), F s x) +
        (F s 1 + F s ((n + 1 : ℕ) : ℝ)) / 2 + (Fp s ((n + 1 : ℕ) : ℝ) - Fp s 1) / 12 -
        (1 / 2 : ℂ) * (∫ x in (1 : ℝ)..((n + 1 : ℕ) : ℝ), B2fract x * Fpp s x))
      atTop (𝓝 (1 / (s - 1) + 1 / 2 + s / 12 - (1 / 2 : ℂ) * (s * (s + 1) * I0 s))) := by
    have h1 := hIFlim
    have h2 := ((tendsto_const_nhds (x := F s 1)).add hFlim).div_const 2
    have h3 := (hFplim.sub_const (Fp s 1)).div_const 12
    have h4 := hJlim.const_mul (1 / 2 : ℂ)
    have := ((h1.add h2).add h3).sub h4
    simpa [hF1, hFp1] using this
  have hSeq : Tendsto (fun n : ℕ =>
      (∫ x in (1 : ℝ)..((n + 1 : ℕ) : ℝ), F s x) +
        (F s 1 + F s ((n + 1 : ℕ) : ℝ)) / 2 + (Fp s ((n + 1 : ℕ) : ℝ) - Fp s 1) / 12 -
        (1 / 2 : ℂ) * (∫ x in (1 : ℝ)..((n + 1 : ℕ) : ℝ), B2fract x * Fpp s x))
      atTop (𝓝 (riemannZeta s)) :=
    hSlim.congr' (Eventually.of_forall (EM_finite hs))
  exact tendsto_nhds_unique hSeq hRHS

/-- The Euler–Maclaurin formula, extended to `Re s > -1`, `s ≠ 1`, by the identity theorem. -/
lemma EM_zeta_of_re {s : ℂ} (hs : -1 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = 1 / (s - 1) + 1 / 2 + s / 12 - (1 / 2 : ℂ) * (s * (s + 1) * I0 s) := by
  set U : Set ℂ := {z : ℂ | -1 < z.re} \ {1} with hUdef
  have hUopen : IsOpen U := (isOpen_lt continuous_const continuous_re).sdiff isClosed_singleton
  -- Decompose `U` into four convex pieces, each containing a point of the next one.
  set A : Set ℂ := {z : ℂ | -1 < z.re ∧ 0 < z.im} with hAdef
  set D : Set ℂ := {z : ℂ | 1 < z.re} with hDdef
  set C : Set ℂ := {z : ℂ | -1 < z.re ∧ z.re < 1} with hCdef
  set B : Set ℂ := {z : ℂ | -1 < z.re ∧ z.im < 0} with hBdef
  have hAconv : Convex ℝ A := (convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_im_gt 0)
  have hDconv : Convex ℝ D := convex_halfSpace_re_gt 1
  have hCconv : Convex ℝ C := (convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_re_lt 1)
  have hBconv : Convex ℝ B := (convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_im_lt 0)
  have hApre : IsPreconnected A := hAconv.isPreconnected
  have hDpre : IsPreconnected D := hDconv.isPreconnected
  have hCpre : IsPreconnected C := hCconv.isPreconnected
  have hBpre : IsPreconnected B := hBconv.isPreconnected
  have hre2I : (2 + I : ℂ).re = 2 := by simp
  have him2I : (2 + I : ℂ).im = 1 := by simp
  have hremI : (-1 / 2 + I : ℂ).re = -1 / 2 := by simp
  have himI : (-1 / 2 + I : ℂ).im = 1 := by simp
  have hremI' : (-1 / 2 - I : ℂ).re = -1 / 2 := by simp
  have himI' : (-1 / 2 - I : ℂ).im = -1 := by simp
  have hmem2I : (2 + I : ℂ) ∈ A ∩ D := by
    rw [hAdef, hDdef]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show -1 < (2 + I : ℂ).re
      rw [hre2I]; norm_num
    · show 0 < (2 + I : ℂ).im
      rw [him2I]; norm_num
    · show 1 < (2 + I : ℂ).re
      rw [hre2I]; norm_num
  have hAD : IsPreconnected (A ∪ D) := IsPreconnected.union' ⟨2 + I, hmem2I.1, hmem2I.2⟩ hApre hDpre
  have hmemCI : (-1 / 2 + I : ℂ) ∈ (A ∪ D) ∩ C := by
    rw [hAdef, hDdef, hCdef]
    refine ⟨Or.inl ⟨?_, ?_⟩, ?_, ?_⟩
    · show -1 < (-1 / 2 + I : ℂ).re
      rw [hremI]; norm_num
    · show 0 < (-1 / 2 + I : ℂ).im
      rw [himI]; norm_num
    · show -1 < (-1 / 2 + I : ℂ).re
      rw [hremI]; norm_num
    · show (-1 / 2 + I : ℂ).re < 1
      rw [hremI]; norm_num
  have hADC : IsPreconnected (A ∪ D ∪ C) :=
    IsPreconnected.union' ⟨-1 / 2 + I, hmemCI.1, hmemCI.2⟩ hAD hCpre
  have hmemBI : (-1 / 2 - I : ℂ) ∈ (A ∪ D ∪ C) ∩ B := by
    rw [hAdef, hDdef, hCdef, hBdef]
    refine ⟨Or.inr ⟨?_, ?_⟩, ?_, ?_⟩
    · show -1 < (-1 / 2 - I : ℂ).re
      rw [hremI']; norm_num
    · show (-1 / 2 - I : ℂ).re < 1
      rw [hremI']; norm_num
    · show -1 < (-1 / 2 - I : ℂ).re
      rw [hremI']; norm_num
    · show (-1 / 2 - I : ℂ).im < 0
      rw [himI']; norm_num
  have hADCB : IsPreconnected (A ∪ D ∪ C ∪ B) :=
    IsPreconnected.union' ⟨-1 / 2 - I, hmemBI.1, hmemBI.2⟩ hADC hBpre
  have hUeq : U = A ∪ D ∪ C ∪ B := by
    ext c
    simp only [hUdef, hAdef, hDdef, hCdef, hBdef, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hre, hne⟩
      by_cases him0 : 0 < c.im
      · exact Or.inl (Or.inl (Or.inl ⟨hre, him0⟩))
      · by_cases him1 : c.im < 0
        · exact Or.inr ⟨hre, him1⟩
        · have him : c.im = 0 := le_antisymm (not_lt.mp him0) (not_lt.mp him1)
          by_cases hre1 : c.re < 1
          · exact Or.inl (Or.inr ⟨hre, hre1⟩)
          · have hre' : 1 < c.re :=
              lt_of_le_of_ne (not_lt.mp hre1) (fun h => hne (Complex.ext h.symm him))
            exact Or.inl (Or.inl (Or.inr hre'))
    · rintro (((h | h) | h) | h)
      · exact ⟨h.1, fun hc => by rw [hc] at h; norm_num at h⟩
      · exact ⟨by linarith [h], fun hc => by rw [hc] at h; norm_num at h⟩
      · exact ⟨h.1, fun hc => by rw [hc] at h; norm_num at h⟩
      · exact ⟨h.1, fun hc => by rw [hc] at h; norm_num at h⟩
  have hUpre : IsPreconnected U := hUeq.symm ▸ hADCB
  -- Analyticity of both sides on `U`.
  set f : ℂ → ℂ := fun z => riemannZeta z -
    (1 / (z - 1) + 1 / 2 + z / 12 - (1 / 2 : ℂ) * (z * (z + 1) * I0 z)) with hfdef
  have hf : AnalyticOnNhd ℂ f U := by
    apply DifferentiableOn.analyticOnNhd _ hUopen
    intro z hz
    have hz1 : z ≠ 1 := fun h => hz.2 (Set.mem_singleton_iff.mpr h)
    have hre : -1 < z.re := hz.1
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.sub (differentiableAt_riemannZeta hz1)
    apply DifferentiableAt.sub
    · apply DifferentiableAt.add
      · apply DifferentiableAt.add
        · exact (differentiableAt_const (1 : ℂ)).div
            (differentiableAt_id.sub (differentiableAt_const 1)) (sub_ne_zero.mpr hz1)
        · exact differentiableAt_const _
      · exact differentiableAt_id.div_const _
    · exact ((differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const 1))).mul
        (I0_differentiableAt hre)).const_mul _
  have hg : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) U := analyticOnNhd_const
  have h2U : (2 : ℂ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hfg : f =ᶠ[𝓝 (2 : ℂ)] (fun _ : ℂ => (0 : ℂ)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)]
      with z hz
    simp only [hfdef]
    rw [EM_zeta hz, sub_self]
  have heq : Set.EqOn f (fun _ : ℂ => (0 : ℂ)) U :=
    hf.eqOn_of_preconnected_of_eventuallyEq hg hUpre h2U hfg
  have hsU : s ∈ U := ⟨hs, fun h => hs1 (Set.mem_singleton_iff.mp h)⟩
  have := heq hsU
  simp only [hfdef] at this
  exact sub_eq_zero.mp this

lemma zeta_half_gt_one : 1 < ‖riemannZeta (1 / 2 : ℂ)‖ := by
  have hEM := EM_zeta_of_re (s := (1 / 2 : ℂ)) (by norm_num) (by norm_num)
  -- `ζ(1/2)` is real, since it is fixed by conjugation.
  have hconj : conj (riemannZeta (1 / 2 : ℂ)) = riemannZeta (1 / 2 : ℂ) := by
    have h := riemannZeta_conj (1 / 2 : ℂ)
    have h2 : conj (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      have h3 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by simp
      rw [h3, Complex.conj_ofReal]
    rw [h2] at h
    exact h.symm
  have him : (riemannZeta (1 / 2 : ℂ)).im = 0 := Complex.conj_eq_iff_im.mp hconj
  -- The Euler–Maclaurin remainder is at most `1/24`.
  have hre : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have hI0 := I0_norm_le (s := (1 / 2 : ℂ)) (by rw [hre]; norm_num)
  rw [hre] at hI0
  norm_num at hI0
  have hn1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hn2 : ‖(1 / 2 : ℂ) + 1‖ = 3 / 2 := by norm_num
  have hR : ‖(1 / 2 : ℂ) * ((1 / 2 : ℂ) * ((1 / 2 : ℂ) + 1) * I0 (1 / 2 : ℂ))‖ ≤ 1 / 24 := by
    have h1 : ‖(1 / 2 : ℂ) * ((1 / 2 : ℂ) * ((1 / 2 : ℂ) + 1) * I0 (1 / 2 : ℂ))‖ =
        (1 / 2) * ((1 / 2) * (3 / 2) * ‖I0 (1 / 2 : ℂ)‖) := by
      rw [norm_mul, norm_mul, norm_mul, hn1, hn2]
    rw [h1]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hI0 (by norm_num)) (by norm_num)).trans (by norm_num)
  -- The main term is `-35/24`.
  have hA : (1 : ℂ) / ((1 / 2 : ℂ) - 1) + 1 / 2 + (1 / 2 : ℂ) / 12 = -35 / 24 := by norm_num
  have hsub : riemannZeta (1 / 2 : ℂ) - (-35 / 24 : ℂ) =
      -((1 / 2 : ℂ) * ((1 / 2 : ℂ) * ((1 / 2 : ℂ) + 1) * I0 (1 / 2 : ℂ))) := by
    rw [hEM, hA]
    ring
  have hnormsub : ‖riemannZeta (1 / 2 : ℂ) - (-35 / 24 : ℂ)‖ ≤ 1 / 24 := by
    rw [hsub, norm_neg]
    exact hR
  have hAre : (-35 / 24 : ℂ).re = -35 / 24 := by norm_num
  have hre_sub : (riemannZeta (1 / 2 : ℂ) - (-35 / 24 : ℂ)).re =
      (riemannZeta (1 / 2 : ℂ)).re - (-35 / 24) := by
    rw [Complex.sub_re, hAre]
  have habs : |(riemannZeta (1 / 2 : ℂ)).re - (-35 / 24)| ≤ 1 / 24 :=
    (hre_sub ▸ Complex.abs_re_le_norm (riemannZeta (1 / 2 : ℂ) - (-35 / 24 : ℂ))).trans hnormsub
  have hupper : (riemannZeta (1 / 2 : ℂ)).re ≤ -17 / 12 := by
    have h2 := (abs_le.mp habs).2
    linarith
  have hnorm : ‖riemannZeta (1 / 2 : ℂ)‖ = |(riemannZeta (1 / 2 : ℂ)).re| := by
    rw [Complex.norm_def, normSq_apply, him, mul_zero, add_zero, Real.sqrt_mul_self_eq_abs]
  rw [hnorm, abs_of_nonpos (by linarith : (riemannZeta (1 / 2 : ℂ)).re ≤ 0)]
  linarith

lemma zeta_half_two_i_lt_one : ‖riemannZeta (1 / 2 + 2 * I)‖ < 1 := by
  have hre : (1 / 2 + 2 * I : ℂ).re = 1 / 2 := by norm_num
  have hs1 : (1 / 2 + 2 * I : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    norm_num at this
  have hEM := EM_zeta_of_re (s := (1 / 2 + 2 * I : ℂ)) (by rw [hre]; norm_num) hs1
  -- The main term evaluates to `173/408 - (31/102) i`.
  have hsinv : (1 : ℂ) / ((1 / 2 + 2 * I : ℂ) - 1) = (-2 - 8 * I) / 17 := by
    rw [div_eq_iff (sub_ne_zero.mpr hs1)]
    norm_num [Complex.ext_iff]
  have hA : (1 : ℂ) / ((1 / 2 + 2 * I : ℂ) - 1) + 1 / 2 + (1 / 2 + 2 * I : ℂ) / 12 =
      (173 / 408 : ℂ) - (31 / 102 : ℂ) * I := by
    rw [hsinv]
    norm_num [Complex.ext_iff]
  rw [hA] at hEM
  have hAnorm : ‖(173 / 408 : ℂ) - (31 / 102 : ℂ) * I‖ = Real.sqrt (2665 / 9792) := by
    rw [norm_eq_sqrt_sq_add_sq]
    congr 1
    norm_num [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  have hAupper : ‖(173 / 408 : ℂ) - (31 / 102 : ℂ) * I‖ ≤ 3 / 5 := by
    rw [hAnorm, Real.sqrt_le_iff]
    constructor <;> norm_num
  -- The remainder is at most `55/192`.
  have hI0 := I0_norm_le (s := (1 / 2 + 2 * I : ℂ)) (by rw [hre]; norm_num)
  rw [hre] at hI0
  norm_num at hI0
  have hsnorm : ‖(1 / 2 + 2 * I : ℂ)‖ = Real.sqrt 17 / 2 := by
    rw [norm_eq_sqrt_sq_add_sq]
    norm_num
  have hs1norm : ‖(1 / 2 + 2 * I : ℂ) + 1‖ = 5 / 2 := by
    rw [norm_eq_sqrt_sq_add_sq]
    norm_num
  have hnhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hsqrt : Real.sqrt 17 ≤ 33 / 8 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  have hR : ‖(1 / 2 : ℂ) * ((1 / 2 + 2 * I : ℂ) * ((1 / 2 + 2 * I : ℂ) + 1) * I0 (1 / 2 + 2 * I : ℂ))‖
      ≤ 55 / 192 := by
    have h1 : ‖(1 / 2 : ℂ) * ((1 / 2 + 2 * I : ℂ) * ((1 / 2 + 2 * I : ℂ) + 1) * I0 (1 / 2 + 2 * I : ℂ))‖ =
        (1 / 2) * (‖(1 / 2 + 2 * I : ℂ)‖ * ‖(1 / 2 + 2 * I : ℂ) + 1‖ * ‖I0 (1 / 2 + 2 * I : ℂ)‖) := by
      rw [norm_mul, norm_mul, norm_mul, hnhalf]
    rw [h1, hsnorm, hs1norm]
    have h2 : (1 / 2 : ℝ) * ((Real.sqrt 17 / 2) * (5 / 2) * ‖I0 (1 / 2 + 2 * I : ℂ)‖)
        ≤ (1 / 2) * ((Real.sqrt 17 / 2) * (5 / 2) * (1 / 9)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hI0 (by positivity)) (by norm_num)
    have h3 : (1 / 2 : ℝ) * ((Real.sqrt 17 / 2) * (5 / 2) * (1 / 9)) = 5 * Real.sqrt 17 / 72 := by ring
    have h4 : 5 * Real.sqrt 17 ≤ 5 * (33 / 8) := mul_le_mul_of_nonneg_left hsqrt (by norm_num)
    linarith
  have hζle : ‖riemannZeta (1 / 2 + 2 * I : ℂ)‖
      ≤ ‖(173 / 408 : ℂ) - (31 / 102 : ℂ) * I‖
        + ‖(1 / 2 : ℂ) * ((1 / 2 + 2 * I : ℂ) * ((1 / 2 + 2 * I : ℂ) + 1) * I0 (1 / 2 + 2 * I : ℂ))‖ := by
    rw [hEM]
    exact norm_sub_le _ _
  have hsum : (3 / 5 : ℝ) + 55 / 192 < 1 := by norm_num
  linarith

lemma exists_norm_eq_one :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 2 ∧ ‖riemannZeta (1 / 2 + t * I)‖ = 1 := by
  have hf0 : ‖riemannZeta (1 / 2 + ((0 : ℝ) : ℂ) * I)‖ = ‖riemannZeta (1 / 2 : ℂ)‖ := by norm_num
  have hf2 : ‖riemannZeta (1 / 2 + ((2 : ℝ) : ℂ) * I)‖ = ‖riemannZeta (1 / 2 + 2 * I)‖ := by norm_num
  have hcont : ContinuousOn (fun t : ℝ => ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖) (Icc (0 : ℝ) 2) := by
    have hh : ContinuousOn (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I) (Icc (0 : ℝ) 2) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    have hζ : ContinuousOn riemannZeta ((fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I) '' Icc (0 : ℝ) 2) := by
      apply continuousOn_of_forall_continuousAt
      intro z hz
      obtain ⟨t, ht, rfl⟩ := hz
      apply (differentiableAt_riemannZeta _).continuousAt
      intro h
      have hre : ((1 / 2 : ℂ) + (t : ℂ) * I).re = 1 / 2 := by
        norm_num [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
      have h' := congrArg Complex.re h
      rw [hre] at h'
      norm_num at h'
    exact continuous_norm.comp_continuousOn (hζ.comp hh (mapsTo_image _ _))
  have h0 : 1 < (fun t : ℝ => ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖) 0 := by
    show 1 < ‖riemannZeta (1 / 2 + ((0 : ℝ) : ℂ) * I)‖
    rw [hf0]
    exact zeta_half_gt_one
  have h2 : (fun t : ℝ => ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖) 2 < 1 := by
    show ‖riemannZeta (1 / 2 + ((2 : ℝ) : ℂ) * I)‖ < 1
    rw [hf2]
    exact zeta_half_two_i_lt_one
  have hmem : (1 : ℝ) ∈ Icc ((fun t : ℝ => ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖) 2)
      ((fun t : ℝ => ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖) 0) := ⟨h2.le, h0.le⟩
  have him := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 2) hcont hmem
  obtain ⟨t, ht, htf⟩ := him
  exact ⟨t, ht.1, ht.2, htf⟩

lemma claim_fails_aux : ¬ OMA.S_mo_114714.Claim := by
  intro h
  obtain ⟨hA, hB, hC⟩ := h
  obtain ⟨t, ht0, ht2, htnorm⟩ := exists_norm_eq_one
  set s : ℂ := 1 / 2 + (t : ℂ) * I with hsdef
  have hre : s.re = 1 / 2 := by
    rw [hsdef]
    norm_num [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
  have hmem : s.re ∈ Set.Ioo (0 : ℝ) 1 := by rw [hre]; norm_num
  -- On the critical line, `1 - s` is the conjugate of `s`.
  have h1s : (1 : ℂ) - s = conj s := by
    apply Complex.ext
    · rw [Complex.sub_re, Complex.one_re, hre, Complex.conj_re, hre]
      norm_num
    · rw [Complex.sub_im, Complex.one_im, Complex.conj_im]
      ring
  have hζ1s : riemannZeta (1 - s) = conj (riemannZeta s) := by
    rw [h1s, riemannZeta_conj]
  have hζs : riemannZeta s ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at htnorm
    norm_num at htnorm
  have hζ1sne : riemannZeta (1 - s) ≠ 0 := by
    rw [hζ1s]
    intro h0
    apply hζs
    have h' := congrArg conj h0
    simpa using h'
  -- Since `‖ζ s‖ = 1`, we have `ζ s * conj (ζ s) = 1`.
  have hprod : riemannZeta s * conj (riemannZeta s) = 1 := by
    rw [Complex.mul_conj, normSq_eq_norm_sq, htnorm]
    norm_num
  have hinv : 1 / riemannZeta (1 - s) = riemannZeta s := by
    rw [hζ1s, div_eq_iff (by
      intro h0
      apply hζs
      have h' := congrArg conj h0
      simpa using h')]
    exact hprod.symm
  have hsum : riemannZeta s + 1 / riemannZeta (1 - s) = 2 * riemannZeta s := by
    rw [hinv]
    ring
  have hnorm2 : ‖riemannZeta s + 1 / riemannZeta (1 - s)‖ = 2 := by
    rw [hsum, norm_mul, htnorm]
    norm_num
  have h2 : ‖riemannZeta s + 1 / riemannZeta (1 - s)‖ - 2 = 0 := by
    rw [hnorm2]
    norm_num
  have hne := hC s hmem hζ1sne h2
  exact hne hre

end OMA.S_mo_114714

theorem Task.claim_fails : ¬ OMA.S_mo_114714.Claim :=
  OMA.S_mo_114714.claim_fails_aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_114714.main) := Task.claim_fails
