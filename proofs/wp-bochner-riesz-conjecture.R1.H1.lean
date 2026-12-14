import OMAReductions.R_wp_bochner_riesz_conjecture_R1

open MeasureTheory intervalIntegral Complex
open scoped ENNReal NNReal Real

namespace BRKernel

/-- `(1 - t^2)^δ` on the open interval. -/
noncomputable def g (δ t : ℝ) : ℝ := (1 - t ^ 2) ^ δ

noncomputable def g1 (δ t : ℝ) : ℝ := -2 * δ * t * (1 - t ^ 2) ^ (δ - 1)

noncomputable def g2 (δ t : ℝ) : ℝ :=
  -2 * δ * (1 - t ^ 2) ^ (δ - 1) + 4 * δ * (δ - 1) * t ^ 2 * (1 - t ^ 2) ^ (δ - 2)

theorem hasDerivAt_base (t : ℝ) : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * t) t := by
  exact ((hasDerivAt_pow 2 t).const_sub 1).congr_deriv (by norm_num)

theorem hasDerivAt_g (δ : ℝ) {t : ℝ} (ht : 0 < 1 - t ^ 2) : HasDerivAt (g δ) (g1 δ t) t := by
  have := (hasDerivAt_base t).rpow_const (p := δ) (Or.inl ht.ne')
  unfold g g1
  grind

theorem hasDerivAt_g1 (δ : ℝ) {t : ℝ} (ht : 0 < 1 - t ^ 2) : HasDerivAt (g1 δ) (g2 δ t) t := by
  have h1 := (hasDerivAt_base t).rpow_const (p := δ - 1) (Or.inl ht.ne')
  have h2 := ((hasDerivAt_id' t).const_mul (-2 * δ)).mul h1
  unfold g1 g2
  refine h2.congr_deriv ?_
  ring

theorem continuousAt_rpow_base (a : ℝ) {t : ℝ} (ht : 0 < 1 - t ^ 2) :
    ContinuousAt (fun t : ℝ => (1 - t ^ 2) ^ a) t :=
  ((hasDerivAt_base t).continuousAt).rpow_const (Or.inl ht.ne')

theorem continuousAt_g2 (δ : ℝ) {t : ℝ} (ht : 0 < 1 - t ^ 2) : ContinuousAt (g2 δ) t := by
  unfold g2
  exact (continuousAt_const.mul (continuousAt_rpow_base _ ht)).add
    ((continuousAt_const.mul (continuousAt_id.pow 2)).mul (continuousAt_rpow_base _ ht))

/-- On `[-1+h, 1-h]` the base is at least `h`. -/
theorem base_ge {h t : ℝ} (hh : 0 < h) (h1 : h ≤ 1) (ht : t ∈ Set.Icc (-1 + h) (1 - h)) :
    h ≤ 1 - t ^ 2 := by
  obtain ⟨ha, hb⟩ := ht
  nlinarith

theorem norm_cexp_mul (c : ℂ) (hc : c.re = 0) (t : ℝ) : ‖cexp (c * t)‖ = 1 := by simp [Complex.norm_exp, hc]

theorem hasDerivAt_V {c : ℂ} (hc0 : c ≠ 0) (t : ℝ) :
    HasDerivAt (fun t : ℝ => cexp (c * t) / c) (cexp (c * t)) t := by
  have h := (((hasDerivAt_id t).ofReal_comp).const_mul c).cexp.div_const c
  refine h.congr_deriv ?_
  field_simp
  simp

theorem ibp_bound {a b : ℝ} (hab : a ≤ b) {u u' : ℝ → ℝ}
    (hu : ∀ t ∈ Set.Icc a b, HasDerivAt u (u' t) t) (hu' : ContinuousOn u' (Set.Icc a b))
    {c : ℂ} (hc0 : c ≠ 0) (hc : c.re = 0) :
    ‖∫ t in a..b, (u t : ℂ) * cexp (c * t)‖ ≤
      (|u a| + |u b|) / ‖c‖ + ‖∫ t in a..b, (u' t : ℂ) * cexp (c * t)‖ / ‖c‖ := by
  have hcont' : ContinuousOn (fun t => (u' t : ℂ)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact Complex.continuous_ofReal.comp_continuousOn hu'
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (u := fun t => (u t : ℂ)) (v := fun t => cexp (c * t) / c) (u' := fun t => (u' t : ℂ))
    (v' := fun t => cexp (c * t))
    (fun t ht => (hu t (by rwa [Set.uIcc_of_le hab] at ht)).ofReal_comp)
    (fun t _ => hasDerivAt_V hc0 t) (hcont'.intervalIntegrable)
    ((by fun_prop : Continuous fun t : ℝ => cexp (c * t)).intervalIntegrable _ _)
  rw [hibp]
  have hint : ∫ t in a..b, (u' t : ℂ) * (cexp (c * t) / c) =
      (∫ t in a..b, (u' t : ℂ) * cexp (c * t)) / c := by
    rw [← intervalIntegral.integral_div]
    congr 1
    funext t
    ring
  rw [hint]
  have hn : ∀ (r : ℝ) (t : ℝ), ‖(r : ℂ) * (cexp (c * t) / c)‖ = |r| / ‖c‖ := by
    intro r t
    rw [norm_mul, norm_div, norm_cexp_mul c hc, Complex.norm_real, Real.norm_eq_abs]
    ring
  calc ‖(u b : ℂ) * (cexp (c * b) / c) - (u a : ℂ) * (cexp (c * a) / c) -
        (∫ t in a..b, (u' t : ℂ) * cexp (c * t)) / c‖
      ≤ ‖(u b : ℂ) * (cexp (c * b) / c)‖ + ‖(u a : ℂ) * (cexp (c * a) / c)‖ +
        ‖(∫ t in a..b, (u' t : ℂ) * cexp (c * t)) / c‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ = _ := by
        rw [hn, hn, norm_div]
        ring

theorem integral_rpow_bound {η h : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hh0 : 0 < h)
    (hh1 : h ≤ 1 / 2) : ∫ s in h..(2 - h), s ^ (η - 2) ≤ 2 * h ^ (η - 1) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc h (2 - h) := by
    rw [Set.uIcc_of_le (by linarith)]
    grind
  rw [integral_rpow (Or.inr ⟨by linarith, h0⟩), show η - 2 + 1 = η - 1 by ring]
  have hA : 0 ≤ (2 - h) ^ (η - 1) := Real.rpow_nonneg (by linarith) _
  have hB : 0 ≤ h ^ (η - 1) := Real.rpow_nonneg hh0.le _
  rw [div_le_iff_of_neg (by linarith)]
  nlinarith

theorem g2_bound {δ η t : ℝ} (hδ : 0 < δ) (hηδ : η ≤ δ) (hη1 : η ≤ 1 / 2)
    (hw0 : 0 < 1 - t ^ 2) (ht1 : t ^ 2 ≤ 1) :
    |g2 δ t| ≤ (2 * δ + 4 * δ * |δ - 1|) * ((1 - t) ^ (η - 2) + (1 + t) ^ (η - 2)) := by
  set w := 1 - t ^ 2 with hw
  have hw1 : w ≤ 1 := by nlinarith
  set P := w ^ (δ - 1)
  set Q := w ^ (δ - 2)
  set Q' := w ^ (η - 2)
  have hP0 : 0 ≤ P := Real.rpow_nonneg hw0.le _
  have hQ0 : 0 ≤ Q := Real.rpow_nonneg hw0.le _
  have hPQ : P ≤ Q := Real.rpow_le_rpow_of_exponent_ge hw0 hw1 (by linarith)
  have hQQ : Q ≤ Q' := Real.rpow_le_rpow_of_exponent_ge hw0 hw1 (by linarith)
  have htQ : t ^ 2 * Q ≤ Q' := (mul_le_of_le_one_left hQ0 ht1).trans hQQ
  have hy : |(δ - 1) * (t ^ 2 * Q)| ≤ |δ - 1| * Q' := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg t) hQ0)]
    exact mul_le_mul_of_nonneg_left htQ (abs_nonneg _)
  have key : g2 δ t = -2 * δ * P + 4 * δ * ((δ - 1) * (t ^ 2 * Q)) := by grind [g2]
  have e1 : |-2 * δ * P| = 2 * δ * P := by grind
  have e2 : |4 * δ * ((δ - 1) * (t ^ 2 * Q))| = 4 * δ * |(δ - 1) * (t ^ 2 * Q)| := by grind
  have hsplit : Q' ≤ (1 - t) ^ (η - 2) + (1 + t) ^ (η - 2) := by
    have hneg : η - 2 ≤ 0 := by linarith
    have hp1 : 0 < 1 - t := by nlinarith
    have hp2 : 0 < 1 + t := by nlinarith
    have hn1 : 0 ≤ (1 - t) ^ (η - 2) := Real.rpow_nonneg hp1.le _
    have hn2 : 0 ≤ (1 + t) ^ (η - 2) := Real.rpow_nonneg hp2.le _
    rcases le_total 0 t with ht | ht
    · have : (1 - t) ≤ w := by nlinarith
      have := Real.rpow_le_rpow_of_nonpos hp1 this hneg
      linarith
    · have : (1 + t) ≤ w := by nlinarith
      have := Real.rpow_le_rpow_of_nonpos hp2 this hneg
      linarith
  rw [key]
  calc |-2 * δ * P + 4 * δ * ((δ - 1) * (t ^ 2 * Q))|
      ≤ |-2 * δ * P| + |4 * δ * ((δ - 1) * (t ^ 2 * Q))| := abs_add_le _ _
    _ = 2 * δ * P + 4 * δ * |(δ - 1) * (t ^ 2 * Q)| := by rw [e1, e2]
    _ ≤ (2 * δ + 4 * δ * |δ - 1|) * Q' := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hsplit (by positivity)

theorem g1_bound {δ η h t : ℝ} (hδ : 0 < δ) (hηδ : η ≤ δ) (hη1 : η < 1)
    (hh0 : 0 < h) (hw : h ≤ 1 - t ^ 2) (ht1 : t ^ 2 ≤ 1) :
    |g1 δ t| ≤ 2 * δ * h ^ (η - 1) := by
  set w := 1 - t ^ 2
  have hw0 : 0 < w := lt_of_lt_of_le hh0 hw
  have hw1 : w ≤ 1 := by nlinarith
  have hta : |t| ≤ 1 := by aesop
  have h1 : w ^ (δ - 1) ≤ w ^ (η - 1) := Real.rpow_le_rpow_of_exponent_ge hw0 hw1 (by linarith)
  have h2 : w ^ (η - 1) ≤ h ^ (η - 1) := Real.rpow_le_rpow_of_nonpos hh0 hw (by linarith)
  have hP0 : 0 ≤ w ^ (δ - 1) := Real.rpow_nonneg hw0.le _
  unfold g1
  rw [show -2 * δ * t * w ^ (δ - 1) = -(2 * δ) * (t * w ^ (δ - 1)) by ring, abs_mul, abs_neg,
    abs_of_pos (by linarith : (0:ℝ) < 2 * δ), abs_mul, abs_of_nonneg hP0]
  apply mul_le_mul_of_nonneg_left _ (by linarith)
  calc |t| * w ^ (δ - 1) ≤ 1 * w ^ (δ - 1) := mul_le_mul_of_nonneg_right hta hP0
    _ ≤ h ^ (η - 1) := by grind

theorem small_rpow_bound {δ η h v : ℝ} (hη0 : 0 < η) (hηδ : η ≤ δ) (hη1 : η ≤ 1)
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) (hv0 : 0 ≤ v) (hv : v ≤ 2 * h) :
    v ^ δ ≤ 2 * h ^ η := by
  have s1 : v ^ δ ≤ v ^ η := by
    rcases hv0.eq_or_lt with hz | hpos
    · rw [← hz, Real.zero_rpow (by linarith), Real.zero_rpow hη0.ne']
    · grind [Real.rpow_le_rpow_of_exponent_ge]
  have s2 : v ^ η ≤ (2 * h) ^ η := Real.rpow_le_rpow hv0 hv hη0.le
  have s3 : (2 * h) ^ η ≤ 2 * h ^ η := by
    rw [Real.mul_rpow (by norm_num) hh0.le]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hh0.le _)
    calc (2:ℝ) ^ η ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hη1
      _ = 2 := Real.rpow_one 2
  linarith

/-- The Bochner-Riesz profile in one variable. -/
noncomputable def m (δ t : ℝ) : ℝ := (max (1 - t ^ 2) 0) ^ δ

theorem continuous_m {δ : ℝ} (hδ : 0 < δ) : Continuous (m δ) :=
  ((continuous_const.sub (continuous_pow 2)).max continuous_const).rpow_const
    (fun _ => Or.inr hδ.le)

theorem m_nonneg (δ t : ℝ) : 0 ≤ m δ t := Real.rpow_nonneg (le_max_right _ _) _

theorem m_le_one {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : m δ t ≤ 1 :=
  Real.rpow_le_one (le_max_right _ _) (max_le (by nlinarith [sq_nonneg t]) zero_le_one) hδ.le

theorem norm_m_cexp {c : ℂ} (hc : c.re = 0) (δ t : ℝ) : ‖(m δ t : ℂ) * cexp (c * t)‖ = m δ t := by
  rw [norm_mul, norm_cexp_mul c hc, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (m_nonneg δ t)]

theorem middle_bound {δ η h : ℝ} (hδ : 0 < δ) (hη0 : 0 < η) (hηδ : η ≤ δ) (hη1 : η ≤ 1 / 2)
    (hh0 : 0 < h) (hh1 : h ≤ 1 / 2) {c : ℂ} (hc0 : c ≠ 0) (hc : c.re = 0) (hch : ‖c‖⁻¹ ≤ h) :
    ‖∫ t in (-1 + h)..(1 - h), (m δ t : ℂ) * cexp (c * t)‖ ≤
      (4 + 4 * δ + 4 * (2 * δ + 4 * δ * |δ - 1|)) * (h * h ^ η) := by
  set a := -1 + h with ha
  set b := 1 - h with hb
  have hab : a ≤ b := by linarith
  have hin : ∀ t ∈ Set.Icc a b, h ≤ 1 - t ^ 2 ∧ t ^ 2 ≤ 1 := by
    intro t ht
    refine ⟨base_ge hh0 (by linarith) ht, ?_⟩
    obtain ⟨h1, h2⟩ := ht
    nlinarith
  have hpos : ∀ t ∈ Set.Icc a b, 0 < 1 - t ^ 2 := fun t ht => lt_of_lt_of_le hh0 (hin t ht).1
  have haI : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hbI : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hcongr : ∫ t in a..b, (m δ t : ℂ) * cexp (c * t) =
      ∫ t in a..b, (g δ t : ℂ) * cexp (c * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hab] at ht
    simp only [m, g, max_eq_left (hpos t ht).le]
  rw [hcongr]
  set C2 := 2 * δ + 4 * δ * |δ - 1| with hC2def
  have hC2 : 0 ≤ C2 := by positivity
  have s1 := ibp_bound hab (u := g δ) (u' := g1 δ) (fun t ht => hasDerivAt_g δ (hpos t ht))
    (fun t ht => (hasDerivAt_g1 δ (hpos t ht)).continuousAt.continuousWithinAt) hc0 hc
  have s2 := ibp_bound hab (u := g1 δ) (u' := g2 δ) (fun t ht => hasDerivAt_g1 δ (hpos t ht))
    (fun t ht => (continuousAt_g2 δ (hpos t ht)).continuousWithinAt) hc0 hc
  have hF1 : ∫ t in a..b, (1 - t) ^ (η - 2) ≤ 2 * h ^ (η - 1) := by
    have := intervalIntegral.integral_comp_sub_left (fun s : ℝ => s ^ (η - 2)) (a := a) (b := b) 1
    rw [this, show 1 - b = h by linarith, show 1 - a = 2 - h by linarith]
    exact integral_rpow_bound hη0 hη1 hh0 hh1
  have hF2 : ∫ t in a..b, (1 + t) ^ (η - 2) ≤ 2 * h ^ (η - 1) := by
    have := intervalIntegral.integral_comp_add_left (fun s : ℝ => s ^ (η - 2)) (a := a) (b := b) 1
    rw [this, show 1 + a = h by linarith, show 1 + b = 2 - h by linarith]
    exact integral_rpow_bound hη0 hη1 hh0 hh1
  have hc1 : ContinuousOn (fun t : ℝ => (1 - t) ^ (η - 2)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact ((continuousAt_const.sub continuousAt_id).rpow_const
      (Or.inl (by linarith [ht.2] : (0:ℝ) < 1 - t).ne')).continuousWithinAt
  have hc2 : ContinuousOn (fun t : ℝ => (1 + t) ^ (η - 2)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (by linarith [ht.1] : (0:ℝ) < 1 + t).ne')).continuousWithinAt
  have hg2c : ContinuousOn (fun t => |g2 δ t|) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact (continuousAt_g2 δ (hpos t ht)).abs.continuousWithinAt
  have s3 : ‖∫ t in a..b, (g2 δ t : ℂ) * cexp (c * t)‖ ≤ C2 * (4 * h ^ (η - 1)) := by
    calc ‖∫ t in a..b, (g2 δ t : ℂ) * cexp (c * t)‖
        ≤ ∫ t in a..b, ‖(g2 δ t : ℂ) * cexp (c * t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ = ∫ t in a..b, |g2 δ t| := by
          refine intervalIntegral.integral_congr fun t _ => ?_
          rw [norm_mul, norm_cexp_mul c hc, mul_one, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∫ t in a..b, C2 * ((1 - t) ^ (η - 2) + (1 + t) ^ (η - 2)) := by
          refine intervalIntegral.integral_mono_on hab hg2c.intervalIntegrable
            ((hc1.add hc2).const_smul C2).intervalIntegrable fun t ht => ?_
          exact g2_bound hδ hηδ hη1 (hpos t ht) (hin t ht).2
      _ = C2 * ((∫ t in a..b, (1 - t) ^ (η - 2)) + ∫ t in a..b, (1 + t) ^ (η - 2)) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable]
      _ ≤ C2 * (4 * h ^ (η - 1)) := by nlinarith
  have hga : |g δ a| ≤ 2 * h ^ η := by
    simp only [g]
    rw [abs_of_nonneg (Real.rpow_nonneg (hpos a haI).le _)]
    exact small_rpow_bound hη0 hηδ (by linarith) hh0 hh1 (hpos a haI).le (by nlinarith)
  have hgb : |g δ b| ≤ 2 * h ^ η := by grind [g]
  have hg1a : |g1 δ a| ≤ 2 * δ * h ^ (η - 1) :=
    g1_bound hδ hηδ (by linarith) hh0 (hin a haI).1 (hin a haI).2
  have hg1b : |g1 δ b| ≤ 2 * δ * h ^ (η - 1) :=
    g1_bound hδ hηδ (by linarith) hh0 (hin b hbI).1 (hin b hbI).2
  set k := ‖c‖⁻¹ with hk
  have hk0 : 0 ≤ k := inv_nonneg.mpr (norm_nonneg _)
  have hhη : 0 ≤ h ^ η := Real.rpow_nonneg hh0.le _
  have hhη1 : 0 ≤ h ^ (η - 1) := Real.rpow_nonneg hh0.le _
  have hrel : h ^ (η - 1) * h = h ^ η := by
    rw [Real.rpow_sub_one hh0.ne']; field_simp
  rw [div_eq_mul_inv, div_eq_mul_inv] at s1 s2
  set I1 := ‖∫ t in a..b, (g1 δ t : ℂ) * cexp (c * t)‖
  set I2 := ‖∫ t in a..b, (g2 δ t : ℂ) * cexp (c * t)‖
  have hI1 : I1 ≤ (4 * δ * h ^ (η - 1) + C2 * (4 * h ^ (η - 1))) * h := by
    refine s2.trans ?_
    rw [← add_mul]
    exact mul_le_mul (by linarith) hch hk0 (by positivity)
  calc ‖∫ t in a..b, (g δ t : ℂ) * cexp (c * t)‖
      ≤ (|g δ a| + |g δ b|) * k + I1 * k := s1
    _ ≤ (4 * h ^ η) * h + ((4 * δ * h ^ (η - 1) + C2 * (4 * h ^ (η - 1))) * h) * h := by
        exact add_le_add (mul_le_mul (by linarith) hch hk0 (by positivity))
          (mul_le_mul hI1 hch hk0 (by positivity))
    _ = (4 + 4 * δ + 4 * C2) * (h * h ^ η) := by grind

theorem kernel_decay {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ,
      ‖∫ t in (-1:ℝ)..1, (m δ t : ℂ) * cexp ((2 * π * x * I) * t)‖ ≤
        C * (1 + |x|) ^ (-(1 + min δ (1 / 2))) := by
  set η := min δ (1 / 2) with hηdef
  have hη0 : 0 < η := lt_min hδ (by norm_num)
  have hηδ : η ≤ δ := min_le_left _ _
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  set C2 := 2 * δ + 4 * δ * |δ - 1| with hC2
  set C0 := 4 + (4 + 4 * δ + 4 * C2) with hC0
  have hC0n : 0 ≤ C0 := by positivity
  refine ⟨4 * C0 + 18, by positivity, fun x => ?_⟩
  set c : ℂ := 2 * π * x * I with hcdef
  have hcre : c.re = 0 := by simp [c]
  have hcont : Continuous (fun t : ℝ => (m δ t : ℂ) * cexp (c * t)) := by
    have := continuous_m hδ
    fun_prop
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => (m δ t : ℂ) * cexp (c * t)) volume a b :=
    fun a b => hcont.intervalIntegrable a b
  have hy0 : 0 ≤ (1 + |x|) ^ (-(1 + η)) := Real.rpow_nonneg (by positivity) _
  by_cases hx : 2 ≤ |x|
  · set h := |x|⁻¹ with hhdef
    have hxpos : 0 < |x| := by linarith
    have hh0 : 0 < h := inv_pos.mpr hxpos
    have hh1 : h ≤ 1 / 2 := by
      rw [hhdef, inv_eq_one_div, div_le_div_iff₀ hxpos (by norm_num)]; linarith
    have hcnorm : ‖c‖ = 2 * π * |x| := by
      simp only [c, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_ofNat, abs_of_pos Real.pi_pos]
    have hc0' : c ≠ 0 := by aesop
    have hch : ‖c‖⁻¹ ≤ h := by
      rw [hcnorm, hhdef]
      apply inv_anti₀ hxpos
      nlinarith [Real.pi_gt_three]
    have hmid := middle_bound hδ hη0 hηδ hη1 hh0 hh1 hc0' hcre hch
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) (-1 + h)) (hi (-1 + h) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (-1 + h) (1 - h)) (hi (1 - h) 1)]
    have hend1 : ‖∫ t in (-1:ℝ)..(-1 + h), (m δ t : ℂ) * cexp (c * t)‖ ≤ 2 * h ^ η * h := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := -1 + h)
        (C := 2 * h ^ η) (f := fun t : ℝ => (m δ t : ℂ) * cexp (c * t)) (fun t ht => by
          rw [Set.uIoc_of_le (by linarith)] at ht
          rw [norm_m_cexp hcre]
          have hp : (1 + t) * (1 - t) ≤ h * 2 :=
            mul_le_mul (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2]) (by linarith)
          exact small_rpow_bound hη0 hηδ (by linarith) hh0 hh1 (le_max_right _ _)
            (max_le (by nlinarith) (by linarith)))
      grind
    have hend2 : ‖∫ t in (1 - h)..1, (m δ t : ℂ) * cexp (c * t)‖ ≤ 2 * h ^ η * h := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - h) (b := 1)
        (C := 2 * h ^ η) (f := fun t : ℝ => (m δ t : ℂ) * cexp (c * t)) (fun t ht => by
          rw [Set.uIoc_of_le (by linarith)] at ht
          rw [norm_m_cexp hcre]
          have hp : (1 - t) * (1 + t) ≤ h * 2 :=
            mul_le_mul (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2]) (by linarith [ht.1, ht.2]) (by linarith)
          exact small_rpow_bound hη0 hηδ (by linarith) hh0 hh1 (le_max_right _ _)
            (max_le (by nlinarith) (by linarith)))
      grind
    have hhη : 0 ≤ h ^ η := Real.rpow_nonneg hh0.le _
    have htot : ‖(∫ t in (-1:ℝ)..(-1 + h), (m δ t : ℂ) * cexp (c * t)) +
        ((∫ t in (-1 + h)..(1 - h), (m δ t : ℂ) * cexp (c * t)) +
          ∫ t in (1 - h)..1, (m δ t : ℂ) * cexp (c * t))‖ ≤ C0 * (h * h ^ η) := by
      refine (norm_add_le _ _).trans ?_
      have h3 := norm_add_le (∫ t in (-1 + h)..(1 - h), (m δ t : ℂ) * cexp (c * t))
        (∫ t in (1 - h)..1, (m δ t : ℂ) * cexp (c * t))
      have : C0 * (h * h ^ η) = 2 * h ^ η * h +
          ((4 + 4 * δ + 4 * C2) * (h * h ^ η) + 2 * h ^ η * h) := by rw [hC0]; ring
      rw [this]
      linarith
    refine htot.trans ?_
    have hstep : h * h ^ η ≤ 4 * (1 + |x|) ^ (-(1 + η)) := by
      have hb : h ≤ 2 * (1 + |x|)⁻¹ := by
        rw [hhdef, inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hxpos (by positivity)]
        grind
      have e1 : h * h ^ η = h ^ (1 + η) := by rw [Real.rpow_add hh0, Real.rpow_one]
      have e2 : (2 * (1 + |x|)⁻¹) ^ (1 + η) = 2 ^ (1 + η) * (1 + |x|) ^ (-(1 + η)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (by positivity),
          Real.rpow_neg (by positivity)]
      have e3 : (2:ℝ) ^ (1 + η) ≤ 4 := by
        calc (2:ℝ) ^ (1 + η) ≤ 2 ^ (2:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 4 := by linarith
      rw [e1]
      calc h ^ (1 + η) ≤ (2 * (1 + |x|)⁻¹) ^ (1 + η) :=
            Real.rpow_le_rpow hh0.le hb (by linarith)
        _ = 2 ^ (1 + η) * (1 + |x|) ^ (-(1 + η)) := e2
        _ ≤ 4 * (1 + |x|) ^ (-(1 + η)) := mul_le_mul_of_nonneg_right e3 hy0
    calc C0 * (h * h ^ η) ≤ C0 * (4 * (1 + |x|) ^ (-(1 + η))) :=
          mul_le_mul_of_nonneg_left hstep hC0n
      _ ≤ (4 * C0 + 18) * (1 + |x|) ^ (-(1 + η)) := by nlinarith
  · push Not at hx
    have hb : ‖∫ t in (-1:ℝ)..1, (m δ t : ℂ) * cexp (c * t)‖ ≤ 2 := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 1)
        (C := 1) (f := fun t : ℝ => (m δ t : ℂ) * cexp (c * t)) (fun t _ => by
          rw [norm_m_cexp hcre]; exact m_le_one hδ t)
      grind
    have hy : 1 / 9 ≤ (1 + |x|) ^ (-(1 + η)) := by
      rw [Real.rpow_neg (by positivity), one_div]
      apply inv_anti₀ (by positivity)
      calc (1 + |x|) ^ (1 + η) ≤ 3 ^ (1 + η) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
        _ ≤ 3 ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 9 := by linarith
    refine hb.trans ?_
    nlinarith

end BRKernel

namespace BRYoung

theorem holder_weight {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : ℝ} (hp : 1 < p)
    {a b : α → ℝ≥0∞} (ha : AEMeasurable a μ) (hb : AEMeasurable b μ) :
    (∫⁻ z, a z * b z ∂μ) ^ p ≤ (∫⁻ z, a z ∂μ) ^ (p - 1) * ∫⁻ z, a z * b z ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  set q := Real.conjExponent p with hq
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq0 : 0 < q := hpq.symm.pos
  have hsum : q⁻¹ + p⁻¹ = 1 := by rw [add_comm]; exact hpq.inv_add_inv_eq_one
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq.symm
    (f := fun z => a z ^ q⁻¹) (g := fun z => a z ^ p⁻¹ * b z)
    (ha.pow_const _) ((ha.pow_const _).mul hb)
  have e1 : ∀ z, ((fun z => a z ^ q⁻¹) * (fun z => a z ^ p⁻¹ * b z)) z = a z * b z := by
    intro z
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (inv_nonneg.mpr hq0.le)
      (inv_nonneg.mpr hp0.le), hsum, ENNReal.rpow_one]
  have e2 : ∀ z, (a z ^ q⁻¹) ^ q = a z := fun z => ENNReal.rpow_inv_rpow hq0.ne' _
  have e3 : ∀ z, (a z ^ p⁻¹ * b z) ^ p = a z * b z ^ p := by
    intro z
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.rpow_inv_rpow hp0.ne']
  simp only [e1, e2, e3] at h
  calc (∫⁻ z, a z * b z ∂μ) ^ p
      ≤ ((∫⁻ z, a z ∂μ) ^ (1 / q) * (∫⁻ z, a z * b z ^ p ∂μ) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow h hp0.le
    _ = (∫⁻ z, a z ∂μ) ^ (p - 1) * ∫⁻ z, a z * b z ^ p ∂μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        have h1 : 1 / q * p = p - 1 := by grind
        have h2 : 1 / p * p = 1 := by field_simp
        rw [h1, h2, ENNReal.rpow_one]

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableAdd₂ E] [MeasurableNeg E] (μ : Measure E) [SFinite μ]
  [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant] [μ.IsNegInvariant]

theorem young {p : ℝ} (hp : 1 < p) {K f : E → ℂ} (hK : AEMeasurable K μ)
    (hf : Measurable f) :
    ∫⁻ x, (∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ ∂μ) ^ p ∂μ ≤
      (∫⁻ z, ‖K z‖ₑ ∂μ) ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  set A := ∫⁻ z, ‖K z‖ₑ ∂μ
  have hchg : ∀ x, ∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ ∂μ = ∫⁻ z, ‖K z‖ₑ * ‖f (x - z)‖ₑ ∂μ := by
    intro x
    have := lintegral_sub_left_eq_self (μ := μ) (fun z => ‖K z‖ₑ * ‖f (x - z)‖ₑ) x
    simpa only [sub_sub_cancel] using this
  have hpt : ∀ x, (∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ ∂μ) ^ p ≤
      A ^ (p - 1) * ∫⁻ z, ‖K z‖ₑ * ‖f (x - z)‖ₑ ^ p ∂μ := by
    intro x
    rw [hchg]
    exact holder_weight μ hp hK.enorm
      (hf.comp (measurable_const.sub measurable_id)).enorm.aemeasurable
  have hmeas : AEMeasurable (Function.uncurry fun x z => ‖K z‖ₑ * ‖f (x - z)‖ₑ ^ p)
      (μ.prod μ) := by
    have h1 : AEMeasurable (fun w : E × E => ‖K w.2‖ₑ) (μ.prod μ) := hK.enorm.comp_snd
    have h2 : Measurable (fun w : E × E => ‖f (w.1 - w.2)‖ₑ ^ p) :=
      ((hf.comp measurable_sub).enorm).pow_const _
    exact h1.mul h2.aemeasurable
  calc ∫⁻ x, (∫⁻ y, ‖K (x - y)‖ₑ * ‖f y‖ₑ ∂μ) ^ p ∂μ
      ≤ ∫⁻ x, A ^ (p - 1) * ∫⁻ z, ‖K z‖ₑ * ‖f (x - z)‖ₑ ^ p ∂μ ∂μ := lintegral_mono hpt
    _ = A ^ (p - 1) * ∫⁻ x, ∫⁻ z, ‖K z‖ₑ * ‖f (x - z)‖ₑ ^ p ∂μ ∂μ :=
        lintegral_const_mul'' _ hmeas.lintegral_prod_right'
    _ = A ^ (p - 1) * ∫⁻ z, ∫⁻ x, ‖K z‖ₑ * ‖f (x - z)‖ₑ ^ p ∂μ ∂μ := by
        rw [lintegral_lintegral_swap hmeas]
    _ = A ^ (p - 1) * ∫⁻ z, ‖K z‖ₑ * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ∂μ := by
        congr 1
        refine lintegral_congr fun z => ?_
        rw [lintegral_const_mul _ (show Measurable (fun x => ‖f (x - z)‖ₑ ^ p) from
          ((hf.comp (measurable_id.sub_const z)).enorm.pow_const _))]
        congr 1
        exact lintegral_sub_right_eq_self (μ := μ) (fun x => ‖f x‖ₑ ^ p) z
    _ = A ^ p * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
        rw [lintegral_mul_const'' _ hK.enorm, ← mul_assoc]
        congr 1
        conv_rhs => rw [show p = (p - 1) + 1 by ring]
        rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one, ENNReal.rpow_one]

end BRYoung

namespace BRMain

open scoped FourierTransform

open BRKernel

abbrev E1 := EuclideanSpace ℝ (Fin 1)

noncomputable def ι1 (t : ℝ) : E1 := WithLp.toLp 2 (fun _ => t)

theorem integral_E1 (φ : E1 → ℂ) : ∫ ξ, φ ξ = ∫ t : ℝ, φ (ι1 t) := by
  have h1 := (PiLp.volume_preserving_toLp (Fin 1)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurableEmbedding φ
  have h2 := ((volume_preserving_funUnique (Fin 1) ℝ).symm _).integral_comp'
    (fun v => φ (WithLp.toLp 2 v))
  calc ∫ ξ, φ ξ = ∫ v : Fin 1 → ℝ, φ (WithLp.toLp 2 v) := h1.symm
    _ = ∫ t, φ (WithLp.toLp 2 ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm t)) := h2.symm
    _ = ∫ t, φ (ι1 t) := by tauto

theorem norm_ι1 (t : ℝ) : ‖ι1 t‖ = |t| := by
  simp [ι1, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem norm_E1 (x : E1) : ‖x‖ = |x 0| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem inner_ι1 (t : ℝ) (x : E1) : inner ℝ (ι1 t) x = t * x 0 := by
  simp [ι1, PiLp.inner_apply, mul_comm]

/-- The multiplier on `E1`. -/
noncomputable def M (δ : ℝ) (ξ : E1) : ℂ := (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ)

theorem M_ι1 (δ t : ℝ) : M δ (ι1 t) = (m δ t : ℂ) := by
  simp only [M, m, norm_ι1, sq_abs]

theorem continuous_M {δ : ℝ} (hδ : 0 < δ) : Continuous (M δ) :=
  Complex.continuous_ofReal.comp
    (((continuous_const.sub (continuous_norm.pow 2)).max continuous_const).rpow_const
      (fun _ => Or.inr hδ.le))

theorem M_eq_zero {δ : ℝ} (hδ : 0 < δ) {ξ : E1} (hξ : 1 ≤ ‖ξ‖) : M δ ξ = 0 := by
  have h : max (1 - ‖ξ‖ ^ 2) 0 = 0 := max_eq_right (by nlinarith)
  simp only [M, h, Real.zero_rpow hδ.ne', Complex.ofReal_zero]

theorem integrable_M {δ : ℝ} (hδ : 0 < δ) : Integrable (M δ) := by
  refine (continuous_M hδ).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E1) 1) fun ξ hξ => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hξ
  exact M_eq_zero hδ hξ.le

theorem norm_M_le {δ : ℝ} (hδ : 0 < δ) (ξ : E1) : ‖M δ ξ‖ ≤ 1 := by
  rw [M, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
  exact Real.rpow_le_one (le_max_right _ _) (max_le (by nlinarith [sq_nonneg ‖ξ‖]) zero_le_one) hδ.le

/-- The kernel. -/
noncomputable def K (δ : ℝ) : E1 → ℂ := 𝓕⁻ (M δ)

theorem K_eq (δ : ℝ) (x : E1) :
    K δ x = ∫ ξ, Complex.exp (↑(2 * π * inner ℝ ξ x) * Complex.I) * M δ ξ := by
  rw [K, Real.fourierInv_eq']
  rfl

theorem K_eq_interval {δ : ℝ} (hδ : 0 < δ) (x : E1) :
    K δ x = ∫ t in (-1:ℝ)..1, (m δ t : ℂ) * Complex.exp ((2 * π * x 0 * Complex.I) * t) := by
  rw [K_eq, integral_E1, intervalIntegral.integral_of_le (by norm_num)]
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-1) 1)]
  · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    simp only [M_ι1, inner_ι1]
    rw [mul_comm]
    congr 2
    push_cast
    ring
  · intro t ht
    have h1 : 1 ≤ |t| := by grind
    rw [M_eq_zero hδ (by rw [norm_ι1]; exact h1), mul_zero]

theorem continuous_K {δ : ℝ} (hδ : 0 < δ) : Continuous (K δ) := by
  have hL : Continuous fun p : E1 × E1 => (-innerₗ E1) p.1 p.2 := by
    have : (fun p : E1 × E1 => (-innerₗ E1) p.1 p.2) = fun p => -inner ℝ p.1 p.2 := by simp
    rw [this]
    exact continuous_inner.neg
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hL (integrable_M hδ)

theorem integrable_K {δ : ℝ} (hδ : 0 < δ) : Integrable (K δ) := by
  obtain ⟨C, hC0, hC⟩ := kernel_decay hδ
  have hη : ((Module.finrank ℝ E1 : ℕ) : ℝ) < 1 + min δ (1 / 2) := by aesop
  refine ((integrable_one_add_norm hη).const_mul C).mono'
    (continuous_K hδ).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [K_eq_interval hδ, norm_E1]
  grind

theorem conv_identity {δ : ℝ} (hδ : 0 < δ) (f : SchwartzMap E1 ℂ) (x : E1) :
    𝓕⁻ (fun ξ : E1 => (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : E1 → ℂ) ξ) x =
      ∫ y, K δ (x - y) * f y := by
  change 𝓕⁻ (fun ξ : E1 => M δ ξ * 𝓕 (f : E1 → ℂ) ξ) x = _
  rw [Real.fourierInv_eq']
  simp_rw [Real.fourier_eq', smul_eq_mul]
  have hMc := continuous_M hδ
  have hint : Integrable (Function.uncurry fun (ξ y : E1) =>
      Complex.exp (↑(2 * π * inner ℝ ξ x) * Complex.I) *
        (M δ ξ * (Complex.exp (↑(-2 * π * inner ℝ y ξ) * Complex.I) * f y)))
      (volume.prod volume) := by
    refine ((integrable_M hδ).norm.mul_prod f.integrable.norm).mono' ?_ ?_
    · exact (by fun_prop : Continuous (Function.uncurry fun (ξ y : E1) =>
        Complex.exp (↑(2 * π * inner ℝ ξ x) * Complex.I) *
          (M δ ξ * (Complex.exp (↑(-2 * π * inner ℝ y ξ) * Complex.I) * f y)))).aestronglyMeasurable
    · filter_upwards with ⟨ξ, y⟩
      simp only [Function.uncurry_apply_pair, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        le_refl]
  calc ∫ ξ, Complex.exp (↑(2 * π * inner ℝ ξ x) * Complex.I) *
        (M δ ξ * ∫ y, Complex.exp (↑(-2 * π * inner ℝ y ξ) * Complex.I) * f y)
      = ∫ ξ, ∫ y, Complex.exp (↑(2 * π * inner ℝ ξ x) * Complex.I) *
          (M δ ξ * (Complex.exp (↑(-2 * π * inner ℝ y ξ) * Complex.I) * f y)) := by
        congr 1
        funext ξ
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    _ = ∫ y, ∫ ξ, Complex.exp (↑(2 * π * inner ℝ ξ x) * Complex.I) *
          (M δ ξ * (Complex.exp (↑(-2 * π * inner ℝ y ξ) * Complex.I) * f y)) :=
        integral_integral_swap hint
    _ = ∫ y, K δ (x - y) * f y := by
        congr 1
        funext y
        rw [K_eq, ← MeasureTheory.integral_mul_const]
        congr 1
        funext ξ
        have e : Complex.exp (↑(2 * π * inner ℝ ξ (x - y)) * Complex.I) =
            Complex.exp (↑(2 * π * inner ℝ ξ x) * Complex.I) *
              Complex.exp (↑(-2 * π * inner ℝ y ξ) * Complex.I) := by
          rw [← Complex.exp_add, inner_sub_right, real_inner_comm y ξ]
          congr 1
          push_cast
          ring
        rw [e]
        ring

end BRMain

open BRMain in
theorem OMA.solution : OMA.R_wp_bochner_riesz_conjecture_R1.H1 := by
  intro p δ hp hδ
  have hKi := integrable_K hδ
  set A := ∫⁻ z, ‖K δ z‖ₑ with hAdef
  have hA : A ≠ ⊤ := hKi.2.ne
  refine ⟨A.toNNReal, fun f => ?_⟩
  rw [ENNReal.coe_toNNReal hA]
  have hp0 : 0 < p := by linarith
  have hP0 : ENNReal.ofReal p ≠ 0 := by simp; linarith
  have hPt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm hP0 hPt, eLpNorm_eq_lintegral_rpow_enorm hP0 hPt,
    ENNReal.toReal_ofReal hp0.le]
  simp_rw [conv_identity hδ f]
  have hpt : ∀ x, ‖∫ y, K δ (x - y) * f y‖ₑ ^ p ≤ (∫⁻ y, ‖K δ (x - y)‖ₑ * ‖f y‖ₑ) ^ p := by
    intro x
    refine ENNReal.rpow_le_rpow ((enorm_integral_le_lintegral_enorm _).trans_eq ?_) hp0.le
    simp
  have hy := BRYoung.young (volume : Measure E1) hp (continuous_K hδ).aemeasurable
    f.continuous.measurable
  calc (∫⁻ x, ‖∫ y, K δ (x - y) * f y‖ₑ ^ p) ^ (1 / p)
      ≤ (A ^ p * ∫⁻ x, ‖(f : E1 → ℂ) x‖ₑ ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow ((lintegral_mono hpt).trans hy) (by positivity)
    _ = A * (∫⁻ x, ‖(f : E1 → ℂ) x‖ₑ ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
