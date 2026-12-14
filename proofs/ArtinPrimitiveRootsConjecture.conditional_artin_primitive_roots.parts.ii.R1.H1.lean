import OMAReductions.R_ArtinPrimitiveRootsConjecture_conditional_artin_primitive_roots_parts_ii_R1
import Mathlib

/-! Unified ultra-compact finite-level Artin density proof for all four H1 problems. -/

namespace OMA_ArtinDensity

namespace N

open Filter MeasureTheory Set Topology
open intervalIntegral (integral_eq_sub_of_hasDerivAt integral_add_adjacent_intervals
  norm_integral_le_of_norm_le_const integral_mono_on integral_of_le
  hasDerivAt_integral_of_dominated_loc_of_deriv_le integral_congr integral_comp_neg)
open Real (norm_eq_abs exp_pos one_le_exp exp_le_exp log_pos pi_pos)
open scoped Real

section
open Complex hiding arctan
open Real (arctan arctan_neg)

abbrev pt (x y : ℝ) : ℂ := (x : ℂ) + y * I

noncomputable def rI (F : ℂ → ℂ) (a b R : ℝ) : ℂ :=
  (∫ x in a..b, F (pt x (-R))) - (∫ x in a..b, F (pt x R)) +
    I * (∫ y in (-R)..R, F (pt b y)) - I * (∫ y in (-R)..R, F (pt a y))

lemma r0 {F : ℂ → ℂ} {a b R : ℝ} (c : DifferentiableOn ℂ F (uIcc a b ×ℂ uIcc (-R) R)) : rI F a b R = 0 := by
  simpa only [rI, pt, smul_eq_mul, ofReal_neg] using
    integral_boundary_rect_eq_zero_of_differentiableOn F ⟨a, -R⟩ ⟨b, R⟩ (by simpa using c)

lemma iA {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ x in a..b, c / (x ^ 2 + c ^ 2) = arctan (b / c) - arctan (a / c) :=
  integral_eq_sub_of_hasDerivAt (fun x _ ↦
    ((Real.hasDerivAt_arctan (x / c)).comp x ((hasDerivAt_id x).div_const c)).congr_deriv (by
      simp only [Pi.div_apply]; field_simp [hc, (by positivity : x ^ 2 + c ^ 2 ≠ 0), (by positivity : 1 + (x / c) ^ 2 ≠ 0)]; ring))
    ((continuous_const.div (by fun_prop) fun _ ↦ by positivity).intervalIntegrable _ _)

lemma rV {δ R : ℝ} (hδ : 0 < δ) (m : 0 < R) : rI (·⁻¹) (-δ) R R = 2 * π * I := by
  have o (x y : ℝ) (hy : y ≠ 0) : pt x y ≠ 0 := fun h ↦ hy (by simpa using congrArg im h)
  have q (a y : ℝ) (ha : a ≠ 0) : pt a y ≠ 0 := fun h ↦ ha (by simpa using congrArg re h)
  have v : (∫ x in (-δ)..R, (pt x (-R))⁻¹) - (∫ x in (-δ)..R, (pt x R)⁻¹) = (2 * I) * ((arctan 1 + arctan (δ / R) : ℝ) : ℂ) := by
    have e (y : ℝ) (hy : y ≠ 0) : ContinuousOn (fun x ↦ (pt x y)⁻¹) (uIcc (-δ) R) := ContinuousOn.inv₀ (by fun_prop) fun x _ ↦ o x y hy
    rw [← intervalIntegral.integral_sub (e (-R) (neg_ne_zero.mpr m.ne')).intervalIntegrable (e R m.ne').intervalIntegrable]
    have g (x : ℝ) : (pt x (-R))⁻¹ - (pt x R)⁻¹ = (2 * I) * ((R / (x ^ 2 + R ^ 2) : ℝ) : ℂ) := by
      have c : ((x ^ 2 + R ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
      rw [inv_sub_inv (o x (-R) (neg_ne_zero.mpr m.ne')) (o x R m.ne'),
        show pt x (-R) * pt x R = ((x ^ 2 + R ^ 2 : ℝ) : ℂ) by dsimp [pt]; push_cast; ring_nf; rw [I_sq]; ring]
      dsimp [pt]; push_cast at c ⊢; field_simp [c]; ring
    simp_rw [g, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    rw [iA m.ne', div_self m.ne', neg_div, arctan_neg]; congr 1; push_cast; ring
  have d (a : ℝ) (ha : a ≠ 0) : I * (∫ y in (-R)..R, (pt a y)⁻¹) = (2 * I) * ((arctan (R / a) : ℝ) : ℂ) := by
    have z (y : ℝ) : I * (pt a y)⁻¹ = ((y / (a ^ 2 + y ^ 2) : ℝ) : ℂ) + I * ((a / (a ^ 2 + y ^ 2) : ℝ) : ℂ) := by
      have c : (a : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : (a ^ 2 + y ^ 2 : ℝ) ≠ 0)
      apply mul_left_cancel₀ (q a y ha); rw [← mul_assoc, mul_comm _ I, mul_assoc, mul_inv_cancel₀ (q a y ha), mul_one]
      dsimp [pt]; push_cast; field_simp [c]; ring_nf; rw [I_sq]; ring
    have k' : Continuous (fun y : ℝ ↦ ((y / (a ^ 2 + y ^ 2) : ℝ) : ℂ)) := continuous_ofReal.comp (continuous_id.div (by fun_prop) fun _ ↦ by positivity)
    have j' : Continuous (fun y : ℝ ↦ I * ((a / (a ^ 2 + y ^ 2) : ℝ) : ℂ)) := continuous_const.mul (continuous_ofReal.comp (continuous_const.div (by fun_prop) fun _ ↦ by positivity))
    rw [← intervalIntegral.integral_const_mul]; simp_rw [z]
    rw [intervalIntegral.integral_add (k'.intervalIntegrable _ _) (j'.intervalIntegrable _ _),
      intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      show ∫ y in (-R)..R, y / (a ^ 2 + y ^ 2) = 0 by
        have h0 := integral_comp_neg (f := fun y : ℝ ↦ y / (a ^ 2 + y ^ 2)) (a := -R) (b := R)
        simp [neg_div, intervalIntegral.integral_neg] at h0; linarith,
      show ∫ y in (-R)..R, a / (a ^ 2 + y ^ 2) = 2 * arctan (R / a) by
        rw [show (fun y : ℝ ↦ a / (a ^ 2 + y ^ 2)) = fun y ↦ a / (y ^ 2 + a ^ 2) by ext y; ring_nf, iA ha, neg_div, arctan_neg]; ring]
    simp; ring
  unfold rI
  rw [v, d R m.ne', d (-δ) (neg_ne_zero.mpr hδ.ne'), div_self m.ne', div_neg, arctan_neg, Real.arctan_one, ofReal_add, ofReal_neg, ofReal_div, ofReal_ofNat]
  have l : ((arctan (δ / R) : ℝ) : ℂ) + ((arctan (R / δ) : ℝ) : ℂ) = π / 2 := by
    rw [← ofReal_add, show R / δ = (δ / R)⁻¹ by rw [inv_div], Real.arctan_inv_of_pos (div_pos hδ m), add_sub_cancel, ofReal_div, ofReal_ofNat]
  linear_combination (2 * I) * l

lemma eB {c k a b : ℝ} (e : k ≠ 0) (f : a ≤ b) {φ : ℝ → ℂ} (hφ : ∀ t ∈ Ioc a b, ‖φ t‖ ≤ c * Real.exp (k * t)) :
    ‖∫ t in a..b, φ t‖ ≤ c * (Real.exp (k * b) - Real.exp (k * a)) / k := by
  have d : Continuous (fun t : ℝ ↦ c * Real.exp (k * t)) := by fun_prop
  rw [← show ∫ t in a..b, c * Real.exp (k * t) = c * (Real.exp (k * b) - Real.exp (k * a)) / k by
    rw [integral_eq_sub_of_hasDerivAt (fun t _ ↦ ((((hasDerivAt_id t).const_mul k).exp.const_mul c).div_const k).congr_deriv (by simp; field_simp [e]))
      (d.intervalIntegrable _ _)]; simp only [id_eq]; ring]
  exact intervalIntegral.norm_integral_le_of_norm_le f (Eventually.of_forall hφ) (d.intervalIntegrable _ _)

lemma tBd {f : ℝ → ℂ} {g : ℂ → ℂ} {B T : ℝ} {z : ℂ} (b : 0 ≤ T) (c : 0 < z.re)
    (d : ∀ t, 0 ≤ t → ‖f t‖ ≤ B) (e : LocallyIntegrableOn f (Ici 0)) (h : g z = ∫ t in Ioi (0 : ℝ), f t * exp (-z * t)) :
    ‖(g z - ∫ t in (0 : ℝ)..T, f t * exp (-z * t)) * exp (T * z)‖ ≤ B / z.re := by
  have o : IntegrableOn (fun t : ℝ ↦ f t * exp (-z * t)) (Ioc 0 T) :=
    ((e.mul_continuousOn (by fun_prop) isClosed_Ici.isLocallyClosed).integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set Ioc_subset_Icc_self
  have q : IntegrableOn (fun t : ℝ ↦ B * Real.exp (-z.re * t)) (Ioi T) := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr c) T).const_mul B
  have v : ∀ᵐ t ∂volume.restrict (Ioi T), ‖f t * exp (-z * t)‖ ≤ B * Real.exp (-z.re * t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp [mul_re]]
    exact mul_le_mul_of_nonneg_right (d t (b.trans ht.le)) (exp_pos _).le
  have hsp := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi o
    (q.mono' ((e.mono_set (Ioi_subset_Ici b)).aestronglyMeasurable.mul (by fun_prop : Continuous fun t : ℝ ↦ exp (-z * t)).aestronglyMeasurable) v)
  rw [Ioc_union_Ioi_eq_Ioi b] at hsp
  rw [show g z - ∫ t in (0 : ℝ)..T, f t * exp (-z * t) = ∫ t in Ioi T, f t * exp (-z * t) by rw [h, hsp, integral_of_le b, add_sub_cancel_left],
    norm_mul, norm_exp, show ((T : ℂ) * z).re = T * z.re by simp [mul_re]]
  have a : ‖∫ t in Ioi T, f t * exp (-z * t)‖ ≤ B * (Real.exp (-z.re * T) / z.re) := by
    rw [← show ∫ t in Ioi T, B * Real.exp (-z.re * t) = B * (Real.exp (-z.re * T) / z.re) by rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr c) T]; ring]
    exact norm_integral_le_of_norm_le q v
  exact (mul_le_mul_of_nonneg_right a (exp_pos _).le).trans_eq (by
    rw [show B * (Real.exp (-z.re * T) / z.re) * Real.exp (T * z.re) = B / z.re * (Real.exp (-z.re * T) * Real.exp (T * z.re)) by ring, ← Real.exp_add, show -z.re * T + T * z.re = 0 by ring, Real.exp_zero, mul_one])

lemma lBd {f : ℝ → ℂ} {B T : ℝ} {z : ℂ} (a : 0 ≤ B) (b : 0 ≤ T) (d : z.re < 0) (e : ∀ t, 0 ≤ t → ‖f t‖ ≤ B) :
    ‖(∫ t in (0 : ℝ)..T, f t * exp (-z * t)) * exp (T * z)‖ ≤ B / (-z.re) := by
  rw [norm_mul, norm_exp, show ((T : ℂ) * z).re = T * z.re by simp [mul_re]]
  have hle := eB (φ := fun t ↦ f t * exp (-z * t)) (c := B) (k := -z.re) (neg_ne_zero.mpr d.ne) b fun t ht ↦ by
    rw [norm_mul, norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp [mul_re]]
    exact mul_le_mul_of_nonneg_right (e t ht.1.le) (exp_pos _).le
  rw [mul_zero, Real.exp_zero] at hle; have : 0 < -z.re := by linarith
  exact (mul_le_mul_of_nonneg_right (hle.trans (by gcongr; linarith : B * (Real.exp (-z.re * T) - 1) / (-z.re) ≤ B * Real.exp (-z.re * T) / (-z.re))) (exp_pos _).le).trans_eq
    (by rw [show B * Real.exp (-z.re * T) / (-z.re) * Real.exp (T * z.re) = B / (-z.re) * (Real.exp (-z.re * T) * Real.exp (T * z.re)) by ring, ← Real.exp_add, show -z.re * T + T * z.re = 0 by ring, Real.exp_zero, mul_one])

lemma gD {f : ℝ → ℂ} {B T : ℝ} (e : 0 ≤ B) (g : 0 < T) (h : ∀ t, 0 ≤ t → ‖f t‖ ≤ B)
    (j : LocallyIntegrableOn f (Ici 0)) : Differentiable ℂ (fun z : ℂ ↦ ∫ t in (0 : ℝ)..T, f t * exp (-z * t)) := fun z₀ ↦ by
  have hfi (z : ℂ) : IntervalIntegrable (fun t : ℝ ↦ f t * exp (-z * t)) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le g.le]
    exact ((j.mul_continuousOn (by fun_prop) isClosed_Ici.isLocallyClosed).integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc).mono_set Ioc_subset_Icc_self
  have a (z : ℂ) : AEStronglyMeasurable (fun t : ℝ ↦ f t * exp (-z * t)) (volume.restrict (uIoc 0 T)) := by rw [uIoc_of_le g.le]; exact (hfi z).1.aestronglyMeasurable
  have a' : AEStronglyMeasurable (fun t : ℝ ↦ f t * (-(t : ℂ) * exp (-z₀ * t))) (volume.restrict (uIoc 0 T)) := by
    have d : AEStronglyMeasurable (fun t : ℝ ↦ (-(t : ℂ)) * (f t * exp (-z₀ * t))) (volume.restrict (uIoc 0 T)) :=
      (by fun_prop : Continuous fun t : ℝ ↦ -(t : ℂ)).aestronglyMeasurable.mul (a z₀)
    exact d.congr (Eventually.of_forall fun _ ↦ by ring)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one) (Eventually.of_forall a) (hfi z₀) a'
    (Eventually.of_forall fun t ht z hz ↦ ?_) (intervalIntegrable_const (c := B * (T * Real.exp ((‖z₀‖ + 1) * T))))
    (Eventually.of_forall fun t _ z _ ↦ by
      have b : HasDerivAt (fun w : ℂ ↦ exp (-w * (t : ℂ))) (-(t : ℂ) * exp (-z * t)) z :=
        (((hasDerivAt_id z).neg.mul_const (t : ℂ)).cexp).congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring_nf)
      exact b.const_mul (f t))).2.differentiableAt
  rw [uIoc_of_le g.le] at ht
  have o : (-z * (t : ℂ)).re ≤ (‖z₀‖ + 1) * T := by
    rw [show (-z * (t : ℂ)).re = -z.re * t by simp [mul_re]]
    have : -z.re ≤ ‖z₀‖ + 1 := (neg_le.mp (neg_le_of_abs_le (abs_re_le_norm z))).trans (by linarith [mem_ball_iff_norm.mp hz, norm_sub_norm_le z z₀])
    nlinarith [ht.1, ht.2, norm_nonneg z₀]
  rw [norm_mul, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg ht.1.le, norm_exp]
  exact mul_le_mul (h t ht.1.le) (mul_le_mul ht.2 (exp_le_exp.mpr o) (exp_pos _).le g.le) (mul_nonneg ht.1.le (exp_pos _).le) e

theorem nw {f : ℝ → ℂ} {g : ℂ → ℂ} {B : ℝ} {U : Set ℂ}
    (hB : 0 ≤ B) (h3 : ∀ t, 0 ≤ t → ‖f t‖ ≤ B) (hq : LocallyIntegrableOn f (Ici 0))
    (hs : IsOpen U) (q5 : {z : ℂ | 0 ≤ z.re} ⊆ U) (qa : DifferentiableOn ℂ g U)
    (qb : ∀ z : ℂ, 0 < z.re → g z = ∫ t in Ioi (0 : ℝ), f t * exp (-z * t)) :
    Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 (g 0)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let R : ℝ := max 1 (24 * B / (π * ε)); have d : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨δ, hδ, hδR, hrU⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < R ∧ (Icc (-δ) R ×ℂ Icc (-R) R) ⊆ U := by
    obtain ⟨r, hr, hsub⟩ := (isCompact_Icc.reProdIm isCompact_Icc : IsCompact ((Icc (0 : ℝ) 0) ×ℂ Icc (-R) R)).exists_thickening_subset_open hs
      fun z hz ↦ q5 (by simp only [mem_reProdIm, mem_Icc] at hz; exact hz.1.1)
    refine ⟨min (r / 2) (R / 2), by positivity, lt_of_le_of_lt (min_le_right _ _) (by linarith), fun z hz ↦ ?_⟩
    simp only [mem_reProdIm, mem_Icc] at hz; by_cases e : 0 ≤ z.re
    · exact q5 e
    · refine hsub (Metric.mem_thickening_iff.mpr ⟨⟨0, z.im⟩, ⟨⟨le_rfl, le_rfl⟩, hz.2⟩, ?_⟩)
      rw [Complex.dist_eq, show z - ⟨0, z.im⟩ = (z.re : ℂ) by apply Complex.ext <;> simp, norm_real, norm_eq_abs, abs_of_neg (not_le.mp e)]
      linarith [hz.1.1, min_le_left (r / 2) (R / 2)]
  have o (x y : ℝ) (hx : x ∈ Icc (-δ) R) (hy : y ∈ Icc (-R) R) : pt x y ∈ Icc (-δ) R ×ℂ Icc (-R) R := by simp [pt, mem_reProdIm, hx, hy]
  let K (z : ℂ) : ℂ := (1 + z ^ 2 / (R : ℂ) ^ 2) / z
  have q (x y : ℝ) (hx : |x| ≤ R) (hy : y = R ∨ y = -R) : ‖K (pt x y)‖ ≤ 3 * |x| / R ^ 2 := by
    have v : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by exact_mod_cast (by rcases hy with rfl | rfl <;> ring : y ^ 2 = R ^ 2)
    have h4 : |y| = R := by rcases hy with rfl | rfl <;> simp [abs_of_pos d]
    have h5 : 1 + (pt x y) ^ 2 / (R : ℂ) ^ 2 = ((x : ℂ) / (R : ℂ) ^ 2) * pt x (2 * y) := by
      dsimp [pt]; push_cast; field_simp [ofReal_ne_zero.mpr d.ne']; ring_nf; rw [I_sq, v]; ring
    have h6 : ‖1 + (pt x y) ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |x| / R := by
      rw [h5, norm_mul, norm_div, norm_pow, norm_real, norm_real, norm_eq_abs, Real.norm_of_nonneg d.le]
      have h7 : ‖pt x (2 * y)‖ ≤ 3 * R := (norm_add_le _ _).trans (by
        rw [norm_mul, norm_I, mul_one, norm_real, norm_real, norm_eq_abs, norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), h4]; linarith)
      exact (mul_le_mul_of_nonneg_left h7 (by positivity)).trans_eq (by field_simp [d.ne'])
    rw [norm_div]; exact (div_le_div₀ (by positivity) h6 d (by rw [← show |(pt x y).im| = R by simp [pt, h4]]; exact abs_im_le_norm _)).trans_eq (by ring)
  have h8 (x y : ℝ) (hx : x = R ∨ x = -R) (hy : |y| ≤ R) : ‖K (pt x y)‖ ≤ 3 / R := by
    have h9 : |x| = R := by rcases hx with rfl | rfl <;> simp [abs_of_pos d]
    have ha : ‖pt x y‖ ^ 2 ≤ 2 * R ^ 2 := by
      rw [Complex.sq_norm, normSq_apply]; simp [pt]
      nlinarith [show x ^ 2 = R ^ 2 by rw [← sq_abs, h9], show y ^ 2 ≤ R ^ 2 by rw [← sq_abs]; nlinarith [abs_nonneg y]]
    have h6 : ‖1 + (pt x y) ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 := (norm_add_le _ _).trans (by
      rw [norm_one, norm_div, norm_pow, norm_pow, norm_real, Real.norm_of_nonneg d.le]
      exact (add_le_add_right (div_le_div_of_nonneg_right ha (by positivity)) 1).trans_eq (by field_simp [d.ne']; norm_num))
    rw [norm_div]; exact div_le_div₀ (by norm_num) h6 d (by rw [← show |(pt x y).re| = R by simp [pt, h9]]; exact abs_re_le_norm _)
  have hb (z : ℂ) (hz : z ≠ 0) : ContinuousAt K z := by dsimp [K]; fun_prop (disch := exact hz)
  have he (y : ℝ) (hy : y = R ∨ y = -R) : Continuous (fun x ↦ K (pt x y)) :=
    continuous_iff_continuousAt.mpr fun _ ↦ (hb _ fun h ↦ by have := congrArg im h; simp [pt] at this; rcases hy with rfl | rfl <;> linarith).comp (by fun_prop : Continuous fun t ↦ pt t y).continuousAt
  have hf : Continuous (fun y ↦ K (pt (-δ) y)) :=
    continuous_iff_continuousAt.mpr fun _ ↦ (hb _ fun h ↦ by have := congrArg re h; simp [pt] at this; linarith).comp (by fun_prop : Continuous fun t ↦ pt (-δ) t).continuousAt
  have hg : ContinuousOn (fun y ↦ g (pt (-δ) y) * K (pt (-δ) y)) (Icc (-R) R) :=
    (qa.continuousOn.comp (by fun_prop) fun y hy ↦ hrU (o (-δ) y ⟨le_rfl, by linarith⟩ hy)).mul hf.continuousOn
  have hh (y : ℝ) (hy : y = R ∨ y = -R) : ContinuousOn (fun x ↦ g (pt x y) * K (pt x y)) (Icc (-δ) 0) :=
    (qa.continuousOn.comp (by fun_prop) fun x hx ↦ hrU (o x y ⟨hx.1, hx.2.trans d.le⟩ (by rcases hy with rfl | rfl <;> exact ⟨by linarith, by linarith⟩))).mul (he y hy).continuousOn
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.image_of_continuousOn hg.norm).bddAbove
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.image_of_continuousOn (hh R (Or.inl rfl)).norm).bddAbove
  obtain ⟨M₃, hM₃⟩ := (isCompact_Icc.image_of_continuousOn (hh (-R) (Or.inr rfl)).norm).bddAbove
  let M : ℝ := max 1 (max M₁ (max M₂ M₃)); have hk : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hm (y) (hy : y ∈ Icc (-R) R) : ‖g (pt (-δ) y) * K (pt (-δ) y)‖ ≤ M := (hM₁ ⟨y, hy, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hn (y) (hy : y = R ∨ y = -R) (x) (hx : x ∈ Icc (-δ) 0) : ‖g (pt x y) * K (pt x y)‖ ≤ M := by
    rcases hy with rfl | rfl
    · exact (hM₂ ⟨x, hx, rfl⟩).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    · exact (hM₃ ⟨x, hx, rfl⟩).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have ho : Tendsto (fun T : ℝ ↦ M * (2 * R * Real.exp (-T * δ) + 2 / T)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ Real.exp (-T * δ)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hδ)).congr fun _ ↦ by simp [neg_mul])
    simpa using ((h1.const_mul (2 * R)).add (tendsto_const_nhds.div_atTop tendsto_id)).const_mul M
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp ho) (π * ε) (by positivity)
  refine ⟨max 1 T₀, fun T hT ↦ ?_⟩
  have j : 0 < T := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hT)
  let gT (z : ℂ) : ℂ := ∫ t in (0 : ℝ)..T, f t * exp (-z * t)
  have l : Differentiable ℂ gT := gD hB j h3 hq
  let F (z : ℂ) : ℂ := (g z - gT z) * (1 + z ^ 2 / (R : ℂ) ^ 2) * exp (T * z)
  let Fz (z : ℂ) : ℂ := F z / z; let ΦT (z : ℂ) : ℂ := gT z * K z * exp (T * z); let ΦG (z : ℂ) : ℂ := g z * K z * exp (T * z)
  have hu : DifferentiableOn ℂ F U :=
    ((qa.sub l.differentiableOn).mul ((differentiable_const 1 |>.add ((differentiable_id.pow 2).div_const _)).differentiableOn)).mul
      ((differentiable_const (T : ℂ) |>.mul differentiable_id).cexp.differentiableOn)
  have hv : DifferentiableOn ℂ (dslope F 0) (uIcc (-δ) R ×ℂ uIcc (-R) R) := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact ((differentiableOn_dslope (hs.mem_nhds (q5 (by simp)))).mpr hu).mono hrU
  have hw : rI Fz (-δ) R R = 2 * π * I * (g 0 - gT 0) := by
    have q0 (a' b' : ℝ) (γ : ℝ → ℂ) (hc : ContinuousOn γ (uIcc a' b')) (h0 : ∀ t ∈ uIcc a' b', γ t ≠ 0) (hU : ∀ t ∈ uIcc a' b', γ t ∈ Icc (-δ) R ×ℂ Icc (-R) R) :
        (∫ t in a'..b', Fz (γ t)) = (∫ t in a'..b', dslope F 0 (γ t)) + F 0 * (∫ t in a'..b', (γ t)⁻¹) := by
      have h1 : IntervalIntegrable (fun t ↦ dslope F 0 (γ t)) volume a' b' :=
        (hv.continuousOn.comp hc fun t ht ↦ by rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact hU t ht).intervalIntegrable
      have h2 : IntervalIntegrable (fun t ↦ F 0 * (γ t)⁻¹) volume a' b' := ((hc.inv₀ h0).const_mul (F 0)).intervalIntegrable
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1 h2]
      exact integral_congr fun t ht ↦ by rw [dslope_of_ne _ (h0 t ht), slope_def_field, sub_zero]; dsimp [Fz]; field_simp [h0 t ht]; ring
    have q1 (y : ℝ) (hy : y = R ∨ y = -R) : (∫ x in (-δ)..R, Fz (pt x y)) = (∫ x in (-δ)..R, dslope F 0 (pt x y)) + F 0 * (∫ x in (-δ)..R, (pt x y)⁻¹) :=
      q0 (-δ) R (pt · y) (by fun_prop) (fun _ _ h ↦ by have := congrArg im h; simp [pt] at this; rcases hy with rfl | rfl <;> linarith)
        (fun x hx ↦ o x y (by rwa [uIcc_of_le (by linarith)] at hx) (by rcases hy with rfl | rfl <;> exact ⟨by linarith, by linarith⟩))
    have q2 (x : ℝ) (hx : x ∈ Icc (-δ) R) (hx0 : x ≠ 0) : (∫ y in (-R)..R, Fz (pt x y)) = (∫ y in (-R)..R, dslope F 0 (pt x y)) + F 0 * (∫ y in (-R)..R, (pt x y)⁻¹) :=
      q0 (-R) R (pt x ·) (by fun_prop) (fun _ _ h ↦ hx0 (by simpa [pt] using congrArg re h)) (fun y hy ↦ o x y hx (by rwa [uIcc_of_le (by linarith)] at hy))
    have hd0 := r0 hv; have hinv := rV hδ d; unfold rI at hd0 hinv ⊢
    rw [q1 (-R) (Or.inr rfl), q1 R (Or.inl rfl), q2 R ⟨by linarith, le_rfl⟩ d.ne', q2 (-δ) ⟨le_rfl, by linarith⟩ (by linarith)]
    rw [← show F 0 = g 0 - gT 0 by simp [F]]; linear_combination hd0 + F 0 * hinv
  have q3 : rI ΦT (-R) (-δ) R = 0 := r0 (by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact (l.differentiableOn.mul (DifferentiableOn.div ((differentiable_const 1 |>.add ((differentiable_id.pow 2).div_const _)).differentiableOn) differentiableOn_id
      fun z hz h0 ↦ by have := hz.1.2; rw [id_eq] at h0; rw [h0, zero_re] at this; linarith)).mul ((differentiable_const (T : ℂ) |>.mul differentiable_id).cexp.differentiableOn))
  have q4 (z : ℂ) : Fz z = ΦG z - ΦT z := by simp only [Fz, F, ΦG, ΦT, K]; ring
  have u (y : ℝ) (hy : y = R ∨ y = -R) : ContinuousOn (fun x ↦ ΦT (pt x y)) (Icc (-R) 0) :=
    (((l.continuous.comp (by fun_prop)).mul (he y hy)).mul (by fun_prop)).continuousOn
  have q6 (y : ℝ) (hy : y = R ∨ y = -R) :
      (∫ x in (-δ)..R, Fz (pt x y)) = (∫ x in (0 : ℝ)..R, Fz (pt x y)) + (∫ x in (-δ)..0, ΦG (pt x y)) - (∫ x in (-δ)..0, ΦT (pt x y)) := by
    have q7 : ContinuousOn (fun x ↦ Fz (pt x y)) (Icc (-δ) R) :=
      (hu.continuousOn.comp (by fun_prop) fun x hx ↦ hrU (o x y hx (by rcases hy with rfl | rfl <;> exact ⟨by linarith, by linarith⟩))).div
        (by fun_prop) fun _ _ h ↦ by have := congrArg im h; simp [pt] at this; rcases hy with rfl | rfl <;> linarith
    have q8 : ContinuousOn (fun x ↦ ΦG (pt x y)) (Icc (-δ) 0) := (hh y hy).mul (by fun_prop)
    rw [(integral_add_adjacent_intervals ((q7.mono (Icc_subset_Icc_right d.le)).intervalIntegrable_of_Icc (by linarith))
        ((q7.mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc d.le)).symm,
      show (∫ x in (-δ)..0, Fz (pt x y)) = (∫ x in (-δ)..0, ΦG (pt x y)) - (∫ x in (-δ)..0, ΦT (pt x y)) by
        rw [← intervalIntegral.integral_sub (q8.intervalIntegrable_of_Icc (by linarith)) (((u y hy).mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (by linarith))]
        exact integral_congr fun _ _ ↦ q4 _]; ring
  have q9 : (∫ y in (-R)..R, Fz (pt (-δ) y)) = (∫ y in (-R)..R, ΦG (pt (-δ) y)) - (∫ y in (-R)..R, ΦT (pt (-δ) y)) := by
    have s : ContinuousOn (fun y ↦ ΦG (pt (-δ) y)) (Icc (-R) R) := hg.mul (by fun_prop)
    have p : ContinuousOn (fun y ↦ ΦT (pt (-δ) y)) (Icc (-R) R) := (((l.continuous.comp (by fun_prop)).mul hf).mul (by fun_prop)).continuousOn
    rw [← intervalIntegral.integral_sub (s.intervalIntegrable_of_Icc (by linarith)) (p.intervalIntegrable_of_Icc (by linarith))]
    exact integral_congr fun _ _ ↦ q4 _
  have qc (y : ℝ) (hy : y = R ∨ y = -R) : (∫ x in (-R)..(-δ), ΦT (pt x y)) + (∫ x in (-δ)..0, ΦT (pt x y)) = ∫ x in (-R)..0, ΦT (pt x y) :=
    integral_add_adjacent_intervals (((u y hy).mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith))
      (((u y hy).mono (Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (by linarith))
  have qd : 2 * π * I * (g 0 - gT 0) =
      ((∫ x in (0 : ℝ)..R, Fz (pt x (-R))) - (∫ x in (0 : ℝ)..R, Fz (pt x R)) + I * (∫ y in (-R)..R, Fz (pt R y))) +
      ((∫ x in (-δ)..0, ΦG (pt x (-R))) - (∫ x in (-δ)..0, ΦG (pt x R)) - I * (∫ y in (-R)..R, ΦG (pt (-δ) y))) -
      ((∫ x in (-R)..0, ΦT (pt x (-R))) - (∫ x in (-R)..0, ΦT (pt x R)) - I * (∫ y in (-R)..R, ΦT (pt (-R) y))) := by
    unfold rI at hw q3; rw [q6 (-R) (Or.inr rfl), q6 R (Or.inl rfl), q9] at hw
    rw [← qc (-R) (Or.inr rfl), ← qc R (Or.inl rfl)]; linear_combination -hw + q3
  have e (x y : ℝ) : (pt x y).re = x := by simp [pt]
  have hH (a b : ℝ) (hab : a ≤ b) (hd : b - a = R) (φ : ℝ → ℂ) (h : ∀ x ∈ Ioc a b, ‖φ x‖ ≤ 3 * B / R ^ 2) : ‖∫ x in a..b, φ x‖ ≤ 3 * B / R :=
    (norm_integral_le_of_norm_le_const (C := 3 * B / R ^ 2) fun x hx ↦ h x (by rwa [uIoc_of_le hab] at hx)).trans_eq (by rw [hd, abs_of_pos d]; field_simp [d.ne'])
  have hV (φ : ℝ → ℂ) (h : ∀ y ∈ Ioc (-R) R, ‖φ y‖ ≤ 3 * B / R ^ 2) : ‖I * (∫ y in (-R)..R, φ y)‖ ≤ 6 * B / R := by
    rw [norm_mul, norm_I, one_mul]
    exact (norm_integral_le_of_norm_le_const (C := 3 * B / R ^ 2) fun y hy ↦ h y (by rwa [uIoc_of_le (by linarith)] at hy)).trans_eq
      (by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; field_simp [d.ne']; ring)
  have qf (y : ℝ) (hy : y = R ∨ y = -R) : ‖∫ x in (0 : ℝ)..R, Fz (pt x y)‖ ≤ 3 * B / R :=
    hH 0 R d.le (sub_zero R) _ fun x hx ↦ by
      rw [show Fz (pt x y) = ((g (pt x y) - gT (pt x y)) * exp (T * pt x y)) * K (pt x y) by simp [Fz, F, K]; ring, norm_mul]
      have hK := q x y (by rw [abs_of_pos hx.1]; exact hx.2) hy; rw [abs_of_pos hx.1] at hK
      have ht := tBd j.le (z := pt x y) (by rw [e]; exact hx.1) h3 hq (qb _ (by rw [e]; exact hx.1))
      rw [e] at ht; exact (mul_le_mul ht hK (norm_nonneg _) (div_nonneg hB hx.1.le)).trans_eq (by field_simp [hx.1.ne', d.ne'])
  have qg : ‖I * (∫ y in (-R)..R, Fz (pt R y))‖ ≤ 6 * B / R := hV _ fun y hy ↦ by
    rw [show Fz (pt R y) = ((g (pt R y) - gT (pt R y)) * exp (T * pt R y)) * K (pt R y) by simp [Fz, F, K]; ring, norm_mul]
    have ht := tBd j.le (z := pt R y) (by rw [e]; exact d) h3 hq (qb _ (by rw [e]; exact d))
    rw [e] at ht; exact (mul_le_mul ht (h8 R y (Or.inl rfl) (abs_le.mpr ⟨hy.1.le, hy.2⟩)) (norm_nonneg _) (div_nonneg hB d.le)).trans_eq (by ring)
  have qh (y : ℝ) (hy : y = R ∨ y = -R) : ‖∫ x in (-R)..0, ΦT (pt x y)‖ ≤ 3 * B / R :=
    hH (-R) 0 (by linarith) (by ring) _ fun x hx ↦ by
      by_cases hx0 : x = 0
      · subst hx0
        have v : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by exact_mod_cast (by rcases hy with rfl | rfl <;> ring : y ^ 2 = R ^ 2)
        have qk : K (pt 0 y) = 0 := by simp [K, pt, mul_pow, I_sq, v]; left; rw [neg_div, div_self (pow_ne_zero 2 (ofReal_ne_zero.mpr d.ne')), add_neg_cancel]
        simp only [ΦT, qk, mul_zero, zero_mul, norm_zero]; positivity
      · have n : x < 0 := lt_of_le_of_ne hx.2 hx0
        rw [show ΦT (pt x y) = (gT (pt x y) * exp (T * pt x y)) * K (pt x y) by simp [ΦT]; ring, norm_mul]
        have hK := q x y (by rw [abs_of_neg n]; linarith [hx.1]) hy; rw [abs_of_neg n] at hK
        have hl := lBd hB j.le (z := pt x y) (by rw [e]; exact n) h3
        rw [e] at hl; exact (mul_le_mul hl hK (norm_nonneg _) (div_nonneg hB (by linarith))).trans_eq (by field_simp [(by linarith : -x ≠ 0), d.ne'])
  have p : ‖I * (∫ y in (-R)..R, ΦT (pt (-R) y))‖ ≤ 6 * B / R := hV _ fun y hy ↦ by
    rw [show ΦT (pt (-R) y) = (gT (pt (-R) y) * exp (T * pt (-R) y)) * K (pt (-R) y) by simp [ΦT]; ring, norm_mul]
    have hl := lBd hB j.le (z := pt (-R) y) (by rw [e]; linarith) h3
    rw [e, neg_neg] at hl; exact (mul_le_mul hl (h8 (-R) y (Or.inr rfl) (abs_le.mpr ⟨hy.1.le, hy.2⟩)) (norm_nonneg _) (div_nonneg hB d.le)).trans_eq (by ring)
  have s : ‖I * (∫ y in (-R)..R, ΦG (pt (-δ) y))‖ ≤ M * (2 * R * Real.exp (-T * δ)) := by
    rw [norm_mul, norm_I, one_mul]
    exact (norm_integral_le_of_norm_le_const (C := M * Real.exp (-T * δ)) fun y hy ↦ by
      rw [uIoc_of_le (by linarith)] at hy; dsimp [ΦG]
      rw [norm_mul, norm_exp, show ((T : ℂ) * pt (-δ) y).re = -T * δ by simp [pt, mul_re]]
      exact mul_le_mul_of_nonneg_right (hm y ⟨hy.1.le, hy.2⟩) (exp_pos _).le).trans_eq (by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring)
  have qn (y : ℝ) (hy : y = R ∨ y = -R) : ‖∫ x in (-δ)..0, ΦG (pt x y)‖ ≤ M / T := by
    have h1 := eB (φ := fun x ↦ ΦG (pt x y)) (c := M) (k := T) j.ne' (by linarith : -δ ≤ 0) fun x hx ↦ by
      dsimp [ΦG]; rw [norm_mul, norm_exp, show ((T : ℂ) * pt x y).re = T * x by simp [pt, mul_re]]
      exact mul_le_mul_of_nonneg_right (hn y hy x ⟨hx.1.le, hx.2⟩) (exp_pos _).le
    rw [mul_zero, Real.exp_zero, mul_neg] at h1
    exact h1.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [exp_pos (-(T * δ))] : 1 - Real.exp (-(T * δ)) ≤ 1) hk.le) j.le).trans_eq (by rw [mul_one]))
  have qo : 2 * π * ‖g 0 - ∫ t in (0 : ℝ)..T, f t‖ ≤ 24 * B / R + M * (2 * R * Real.exp (-T * δ) + 2 / T) := by
    rw [← show ‖2 * π * I * (g 0 - gT 0)‖ = 2 * π * ‖g 0 - ∫ t in (0 : ℝ)..T, f t‖ by
      rw [show gT 0 = ∫ t in (0 : ℝ)..T, f t by simp [gT], norm_mul, norm_mul, norm_mul, norm_I, mul_one,
        show ‖(2 : ℂ)‖ = 2 by norm_num, norm_real, Real.norm_of_nonneg pi_pos.le], qd]
    have m (a b c : ℂ) : ‖a - b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by linarith [norm_add_le (a - b) c, norm_sub_le a b]
    have m' (a b c : ℂ) : ‖a - b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by linarith [norm_sub_le (a - b) c, norm_sub_le a b]
    have qq (A B' C : ℂ) : ‖A + B' - C‖ ≤ ‖A‖ + ‖B'‖ + ‖C‖ := by linarith [norm_sub_le (A + B') C, norm_add_le A B']
    refine ((qq _ _ _).trans (add_le_add (add_le_add (m _ _ _) (m' _ _ _)) (m' _ _ _))).trans (by
      linarith [qf (-R) (Or.inr rfl), qf R (Or.inl rfl), qg, qn (-R) (Or.inr rfl), qn R (Or.inl rfl), s,
        qh (-R) (Or.inr rfl), qh R (Or.inl rfl), p,
        show 24 * B / R = 3 * B / R + 3 * B / R + 6 * B / R + 3 * B / R + 3 * B / R + 6 * B / R by ring,
        show M * (2 * R * Real.exp (-T * δ) + 2 / T) = M * (2 * R * Real.exp (-T * δ)) + M / T + M / T by ring])
  have qr : M * (2 * R * Real.exp (-T * δ) + 2 / T) < π * ε := by
    have h := hT₀ T (le_trans (le_max_right _ _) hT); rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
  have qs : 24 * B / R ≤ π * ε := by
    by_cases hB0 : B = 0
    · subst hB0; simp; positivity
    · rw [div_le_iff₀ d]; linarith [(div_le_iff₀ (by positivity : 0 < π * ε)).mp (le_max_right 1 (24 * B / (π * ε)))]
  rw [dist_eq_norm, norm_sub_rev]; nlinarith [pi_pos]

end

section
open Real
open Complex (reCLM ofReal_re norm_real continuous_re)

theorem pL {ψ : ℝ → ℝ} {g : ℂ → ℂ} {C : ℝ} {U : Set ℂ}
    (hψm : MonotoneOn ψ (Ici 1)) (hψn : ∀ x, 1 ≤ x → 0 ≤ ψ x) (hψl : ∀ x, 1 ≤ x → ψ x ≤ C * x)
    (hψloc : LocallyIntegrableOn (fun t : ℝ ↦ ((exp (-t) * ψ (exp t) - 1 : ℝ) : ℂ)) (Ici 0))
    (h0 : IsOpen U) (h3 : {z : ℂ | 0 ≤ z.re} ⊆ U) (h4 : DifferentiableOn ℂ g U)
    (h5 : ∀ z : ℂ, 0 < z.re → g z = ∫ t in Ioi (0 : ℝ), ((exp (-t) * ψ (exp t) - 1 : ℝ) : ℂ) * Complex.exp (-z * t)) :
    Tendsto (fun x : ℝ ↦ ψ x / x) atTop (𝓝 1) := by
  let F (t : ℝ) : ℝ := exp (-t) * ψ (exp t) - 1
  have o (u : ℝ) : exp (-u) * exp u = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have hC : 0 ≤ C := by linarith [hψn 1 le_rfl, hψl 1 le_rfl]
  have q (t : ℝ) (ht : 0 ≤ t) : ‖(F t : ℂ)‖ ≤ C + 1 := by
    rw [norm_real, norm_eq_abs, abs_le]
    have h1 := mul_nonneg (exp_pos (-t)).le (hψn _ (one_le_exp ht))
    have h2 : exp (-t) * ψ (exp t) ≤ C := (mul_le_mul_of_nonneg_left (hψl _ (one_le_exp ht)) (exp_pos _).le).trans_eq (by rw [mul_left_comm, o, mul_one])
    exact ⟨by linarith, by linarith⟩
  have v : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, F t) atTop (𝓝 (g 0).re) :=
    ((continuous_re.tendsto (g 0)).comp (nw (by linarith : 0 ≤ C + 1) q hψloc h0 h3 h4 h5)).congr fun _ ↦ by simp [intervalIntegral.integral_ofReal]
  have k (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable F volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (reCLM.integrable_comp ((hψloc.integrableOn_compact_subset (fun _ hx ↦ ha.trans hx.1) isCompact_Icc).mono_set Ioc_subset_Icc_self)).congr
      (Eventually.of_forall fun _ ↦ by simp only [Complex.reCLM_apply, ofReal_re, F])
  have r {η : ℝ} (hη : 0 < η) : ∃ T₀ : ℝ, ∀ a b : ℝ, max 0 T₀ ≤ a → a ≤ b → |∫ u in a..b, F u| < η := by
    obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp v) (η / 2) (by linarith)
    refine ⟨T₀, fun a b ha hab ↦ ?_⟩
    have p : 0 ≤ a := le_trans (le_max_left _ _) ha
    have hadd := integral_add_adjacent_intervals (k 0 a le_rfl p) (k a b p hab)
    have h1 := hT₀ b (by linarith [le_max_right 0 T₀]); have h2 := hT₀ a (le_trans (le_max_right _ _) ha)
    rw [dist_eq] at h1 h2; rw [show ∫ u in a..b, F u = (∫ u in (0 : ℝ)..b, F u) - (∫ u in (0 : ℝ)..a, F u) by linarith]
    have := abs_sub_le (∫ u in (0 : ℝ)..b, F u) (g 0).re (∫ u in (0 : ℝ)..a, F u); rw [abs_sub_comm (g 0).re] at this; linarith
  have n (a b c s : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hs : |s| = 1) (h : ∀ u ∈ Icc a b, c ≤ s * F u) : (b - a) * c ≤ |∫ u in a..b, F u| := by
    have e : (b - a) * c ≤ ∫ u in a..b, s * F u := by
      rw [show (b - a) * c = ∫ _ in a..b, c by rw [intervalIntegral.integral_const, smul_eq_mul]]
      exact integral_mono_on hab intervalIntegrable_const ((k a b ha hab).const_mul s) h
    rw [intervalIntegral.integral_const_mul] at e; exact e.trans ((le_abs_self _).trans_eq (by rw [abs_mul, hs, one_mul]))
  rw [Metric.tendsto_atTop]; intro ε hε
  set δ : ℝ := min (ε / 2) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num); have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have d : 0 < 1 - δ := by linarith
  have j : 0 < 1 + δ := by linarith
  let h₁ := log (1 + δ); let h₂ := log (1 / (1 - δ))
  obtain ⟨T₁, hT₁⟩ := r (mul_pos (log_pos (by linarith : 1 < 1 + δ)) (div_pos hδ0 j))
  obtain ⟨T₂, hT₂⟩ := r (mul_pos (log_pos (by rw [one_lt_div d]; linarith : (1 : ℝ) < 1 / (1 - δ))) (div_pos hδ0 d))
  let Tm : ℝ := max 1 (max (max 0 T₁) (max 0 T₂ + h₂))
  refine ⟨exp Tm, fun x hx ↦ ?_⟩
  have f : 0 < x := lt_of_lt_of_le (exp_pos Tm) hx; set t : ℝ := log x
  have h9 : Tm ≤ t := (le_log_iff_exp_le f).mpr hx; have m : exp t = x := exp_log f
  have hd : 1 ≤ Tm := le_max_left _ _
  have he : ψ x / x < 1 + 2 * δ := by
    by_contra h5; push Not at h5
    have hψt : (1 + 2 * δ) * exp t ≤ ψ (exp t) := by rw [m]; exact (le_div_iff₀ f).mp h5
    have hf : 0 < h₁ := log_pos (by linarith)
    have hli := n t (t + h₁) (δ / (1 + δ)) 1 (by linarith) (by linarith) (by norm_num) fun u hu ↦ by
      have e : (1 + δ)⁻¹ * exp (-t) ≤ exp (-u) := by
        rw [exp_neg, exp_neg, ← mul_inv]
        exact inv_anti₀ (exp_pos u) ((exp_le_exp.mpr hu.2).trans_eq (by rw [exp_add, exp_log j, mul_comm]))
      have hc : (1 + 2 * δ) / (1 + δ) ≤ exp (-u) * ψ (exp u) :=
        (by rw [show ((1 + δ)⁻¹ * exp (-t)) * ((1 + 2 * δ) * exp t) = (1 + 2 * δ) / (1 + δ) * (exp (-t) * exp t) by ring, o, mul_one] : (1 + 2 * δ) / (1 + δ) = _).trans_le
          (mul_le_mul e (hψt.trans (hψm (one_le_exp (by linarith)) (one_le_exp (by linarith [hu.1])) (exp_le_exp.mpr hu.1))) (by positivity) (exp_pos _).le)
      have : (1 + 2 * δ) / (1 + δ) - 1 = δ / (1 + δ) := by field_simp [j.ne']; ring
      dsimp [F]; linarith
    rw [add_sub_cancel_left] at hli
    linarith [hT₁ t (t + h₁) (by linarith [le_max_left (max 0 T₁) (max 0 T₂ + h₂), le_max_right 1 (max (max 0 T₁) (max 0 T₂ + h₂))]) (by linarith)]
  have hg : 1 - 2 * δ < ψ x / x := by
    by_contra hle; push Not at hle
    have hψt : ψ (exp t) ≤ (1 - 2 * δ) * exp t := by rw [m]; exact (div_le_iff₀ f).mp hle
    have hh : 0 < h₂ := log_pos (by rw [one_lt_div d]; linarith)
    have l : max 0 T₂ ≤ t - h₂ := by linarith [le_max_right (max 0 T₁) (max 0 T₂ + h₂), le_max_right 1 (max (max 0 T₁) (max 0 T₂ + h₂))]
    have y : 0 ≤ t - h₂ := le_trans (le_max_left _ _) l
    have hli := n (t - h₂) t (δ / (1 - δ)) (-1) y (by linarith) (by norm_num) fun u hu ↦ by
      have e : exp (-u) ≤ (1 - δ)⁻¹ * exp (-t) := by
        rw [exp_neg, exp_neg, ← mul_inv]
        exact inv_anti₀ (mul_pos d (exp_pos t)) ((by rw [exp_sub, exp_log (div_pos zero_lt_one d)]; field_simp [d.ne'] :
          (1 - δ) * exp t = exp (t - h₂)).trans_le (exp_le_exp.mpr hu.1))
      have hc : exp (-u) * ψ (exp u) ≤ (1 - 2 * δ) / (1 - δ) :=
        (mul_le_mul e ((hψm (one_le_exp (by linarith [hu.1])) (one_le_exp (by linarith)) (exp_le_exp.mpr hu.2)).trans hψt)
          (hψn _ (one_le_exp (by linarith [hu.1]))) (mul_nonneg (inv_nonneg.mpr d.le) (exp_pos _).le)).trans_eq
          (by rw [show ((1 - δ)⁻¹ * exp (-t)) * ((1 - 2 * δ) * exp t) = (1 - 2 * δ) / (1 - δ) * (exp (-t) * exp t) by ring, o, mul_one])
      have : 1 - (1 - 2 * δ) / (1 - δ) = δ / (1 - δ) := by field_simp [d.ne']; ring
      dsimp [F]; linarith
    rw [sub_sub_cancel] at hli; linarith [hT₂ (t - h₂) t l (by linarith)]
  rw [dist_eq, abs_lt]
  have : 2 * δ ≤ ε := by linarith [min_le_left (ε / 2) (1 / 4)]
  exact ⟨by linarith, by linarith⟩

end

end N

section
noncomputable section
namespace W

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone NumberField.Units dirichletUnitTheorem Set
  MeasureTheory Complex Filter Ideal Function Asymptotics
open Module (finrank Basis)
open ClassGroup (mk0)
open Fintype (card)
open Real (norm_eq_abs)
open Subtype (ext)
open Finset (sum_congr sum_sub_distrib sum_const sum_mul sum_le_sum card_le_card card_biUnion_le card_sdiff_add_card_eq_card prod_congr prod_const prod_const_one)
open Nat (cast_pos cast_le cast_sub cast_one cast_mul cast_sum cast_nonneg cast_ne_zero one_le_cast)
open scoped Real NNReal ENNReal Topology nonZeroDivisors Classical Pointwise

lemma cS (b : ℕ → ℂ) {r : ℝ} (e : 0 ≤ r)
    (g : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, b j) =O[atTop] fun n ↦ (n : ℝ) ^ r) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {s | r < s.re} ∧ ∀ s : ℂ, r < s.re → LSeriesSummable b s → G s = LSeries b s := by
  let B (t : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, b n
  have o {t : ℝ} (ht : t < 1) : B t = 0 := by simp [B, Nat.floor_eq_zero.mpr ht]
  have q : B =O[atTop] (fun t : ℝ ↦ t ^ r) :=
    (g.comp_tendsto tendsto_nat_floor_atTop).trans (isEquivalent_nat_floor.isBigO.rpow e (eventually_ge_atTop 0))
  have v : LocallyIntegrableOn B (Ioi 0) := by
    have d : LocallyIntegrableOn (fun _ : ℝ ↦ (1 : ℂ)) (Ici 0) := continuousOn_const.locallyIntegrableOn measurableSet_Ici
    simpa only [one_mul] using (locallyIntegrableOn_mul_sum_Icc b (m := 1) (le_refl (0 : ℝ)) d).mono_set Ioi_subset_Ici_self
  have z (u : ℝ) : B =O[𝓝[>] 0] fun t : ℝ ↦ t ^ u := IsBigO.of_bound 1 (by
    filter_upwards [(eventually_lt_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with t ht
    rw [o ht, norm_zero, one_mul]; exact norm_nonneg _)
  refine ⟨fun s ↦ s * mellin B (-s), DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_) (isOpen_lt continuous_const continuous_re), fun s hs hsum ↦ ?_⟩
  · have c : DifferentiableAt ℂ (mellin B) (-s) :=
      mellin_differentiableAt_of_isBigO_rpow (a := -r) (b := (-s).re - 1) v
        (by simpa using q) (by simpa using hs) (z _) (by linarith)
    exact (differentiableAt_id.mul (c.comp s differentiableAt_id.neg)).differentiableWithinAt
  rw [LSeries_eq_mul_integral b e hs hsum g]; unfold mellin; simp only [smul_eq_mul]
  rw [← integral_Ici_eq_integral_Ioi (x := (1 : ℝ)),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) (f := fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) * B t)
      measurableSet_Ioi (fun t ht ↦ lt_of_lt_of_le (zero_lt_one : (0 : ℝ) < 1) (mem_Ici.mp ht))
      (fun t ht ↦ by simp [o (lt_of_not_ge ht.2)])]
  exact congrArg (s * ·) (setIntegral_congr_fun measurableSet_Ici fun t _ ↦ by rw [neg_add']; exact mul_comm _ _)

theorem e1 {ι : Type*} (a : ι → ℝ) (z : ι → ℂ)
    (b : ∀ i, 0 ≤ a i) (b' : ∀ i, a i < 1) (c : ∀ i, ‖z i‖ = 1)
    (d : Summable (fun i ↦ -log (1 - (a i : ℂ))))
    (e : Summable (fun i ↦ -log (1 - (a i : ℂ) * z i)))
    (f : Summable (fun i ↦ -log (1 - (a i : ℂ) * z i ^ 2))) :
    1 ≤ ‖exp (∑' i, -log (1 - (a i : ℂ))) ^ 3 *
      exp (∑' i, -log (1 - (a i : ℂ) * z i)) ^ 4 *
      exp (∑' i, -log (1 - (a i : ℂ) * z i ^ 2))‖ := by
  have h₀ := (hasSum_re d.hasSum).summable.mul_left 3
  have h₁ := (hasSum_re e.hasSum).summable.mul_left 4
  have h₂ := (hasSum_re f.hasSum).summable
  simp only [← exp_nat_mul, Nat.cast_ofNat, ← exp_add, norm_exp, add_re, mul_re,
    re_ofNat, im_ofNat, zero_mul, sub_zero, Real.one_le_exp_iff]
  rw [re_tsum d, re_tsum e, re_tsum f, ← tsum_mul_left, ← tsum_mul_left, ← h₀.tsum_add h₁, ← (h₀.add h₁).tsum_add h₂]
  refine tsum_nonneg fun i ↦ ?_
  have o : ‖(a i : ℂ)‖ < 1 := by simpa only [Complex.norm_of_nonneg (b i)] using b' i
  have q : ‖(a i : ℂ) * z i‖ < 1 := by rwa [norm_mul, c i, mul_one]
  have v : ‖(a i : ℂ) * z i ^ 2‖ < 1 := by rwa [norm_mul, norm_pow, c i, one_pow, mul_one]
  rw [← ((hasSum_re <| hasSum_taylorSeries_neg_log o).mul_left 3).add
    ((hasSum_re <| hasSum_taylorSeries_neg_log q).mul_left 4) |>.add
    (hasSum_re <| hasSum_taylorSeries_neg_log v) |>.tsum_eq]
  refine tsum_nonneg fun n ↦ ?_
  simp only [← ofReal_pow, div_natCast_re, ofReal_re, mul_pow, mul_re, ofReal_im, zero_mul, sub_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · simp only [← mul_div_assoc, ← add_div]
    refine div_nonneg ?_ n.cast_nonneg
    rw [← pow_mul, pow_mul', sq, mul_re, ← sq, ← sq, ← sq_norm_sub_sq_re, norm_pow, c i]
    convert! (show 0 ≤ 2 * a i ^ n * ((z i ^ n).re + 1) ^ 2 by have := b i; positivity) using 1; ring

theorem bN (Z : ℂ → ℂ) (t : ℝ)
    (a : (fun x : ℝ ↦ Z (1 + x)) =O[𝓝[>] 0] fun x ↦ (1 : ℂ) / x)
    (b : DifferentiableAt ℂ Z (1 + I * t)) (c : ContinuousAt Z (1 + 2 * I * t))
    (d : ∀ x : ℝ, 0 < x → 1 ≤ ‖Z (1 + x) ^ 3 * Z (1 + x + I * t) ^ 4 * Z (1 + x + 2 * I * t)‖) : Z (1 + I * t) ≠ 0 := by
  intro hz
  have o : (fun x : ℝ ↦ Z (1 + x + I * t)) =O[𝓝[>] 0] fun x ↦ (x : ℂ) := by
    simp_rw [add_comm (1 : ℂ), add_assoc]; have h := b.hasDerivAt; rw [← zero_add (1 + _)] at h
    simpa only [zero_add, hz, sub_zero] using (isBigO_comp_ofReal_nhds (h.comp_add_const 0 _).differentiableAt.isBigO_sub).mono nhdsWithin_le_nhds
  have q : (fun x : ℝ ↦ Z (1 + x + 2 * I * t)) =O[𝓝[>] 0] fun _ ↦ (1 : ℂ) := by
    apply IsBigO.mono _ nhdsWithin_le_nhds; simp_rw [add_comm (1 : ℂ), add_assoc]; rw [← zero_add (1 + _)] at c
    exact (c.comp (f := fun x : ℝ ↦ x + (1 + 2 * I * t)) (x := 0) (by fun_prop)).tendsto.isBigO_one ℂ
  have v (x : ℝ) : ((1 / x) ^ 3 * x ^ 4 * 1 : ℂ) = x := by
    rcases eq_or_ne x 0 with rfl | hx
    · norm_num
    · have : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx; field_simp
  have z : (fun _ : ℝ ↦ (1 : ℝ)) =O[𝓝[>] 0] fun x : ℝ ↦ Z (1 + x) ^ 3 * Z (1 + x + I * t) ^ 4 * Z (1 + x + 2 * I * t) :=
    IsBigO.of_bound' (eventually_nhdsWithin_of_forall fun x hx ↦ (norm_one (α := ℝ)).symm ▸ d x hx)
  have h := ((a.pow 3).mul (o.pow 4)).mul q; simp only [v] at h
  have hh := (z.trans h).norm_right; simp only [norm_real] at hh
  exact isLittleO_irrefl (.of_forall fun _ ↦ one_ne_zero) (hh.of_norm_right.trans_isLittleO (isLittleO_id_one.mono nhdsWithin_le_nhds))

lemma lC {ι : Type*} [Fintype ι] (s : Set (ι → ℝ)) (h0 : Bornology.IsBounded s)
    (h9 : ∃ (m : ℕ) (M : ℝ≥0) (φ : Fin m → (Fin (card ι - 1) → ℝ) → (ι → ℝ)),
      (∀ j, LipschitzOnWith M (φ j) (Icc 0 1)) ∧ frontier s ⊆ ⋃ j, φ j '' Icc 0 1) :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
      |(Nat.card {z : ι → ℤ // (fun i ↦ (z i : ℝ)) ∈ t • s} : ℝ) - volume.real s * t ^ card ι| ≤ C * t ^ (card ι - 1) := by
  classical
  obtain ⟨m, M, φ, hφ, hcov⟩ := h9
  let d := card ι; let K : ℕ := ⌈(M : ℝ)⌉₊ + 1
  refine ⟨(m : ℝ) * ((2 * K + 2 : ℕ) : ℝ) ^ d * 2 ^ (d - 1), fun t ht ↦ ?_⟩
  have o : 0 < t := lt_of_lt_of_le zero_lt_one ht
  let st : Set (ι → ℝ) := t • s
  let e (z : ι → ℤ) : Set (ι → ℝ) := univ.pi fun i ↦ Ioc ((z i : ℝ) - 1) (z i : ℝ)
  have q {a b : ℤ} (h : (a : ℝ) ≤ b) : a ≤ b := Int.cast_le.mp h
  have v (x : ι → ℝ) (z : ι → ℤ) : x ∈ e z ↔ ∀ i, ⌈x i⌉ = z i := by
    simp only [e, mem_univ_pi, mem_Ioc]; exact forall_congr' fun i ↦ Int.ceil_eq_iff.symm
  have n (z : ι → ℤ) : (fun i ↦ (z i : ℝ)) ∈ e z := (v _ z).mpr fun i ↦ Int.ceil_intCast (z i)
  have h3 : Pairwise (Disjoint on e) := fun z₁ z₂ hne ↦ disjoint_left.mpr fun x h1 h2 ↦
    hne (funext fun i ↦ ((v x z₁).mp h1 i).symm.trans ((v x z₂).mp h2 i))
  have h4 (z : ι → ℤ) : volume (e z) = 1 := by simp only [e, Real.volume_pi_Ioc, sub_sub_cancel, ENNReal.ofReal_one, prod_const_one]
  let mC : Set (ι → ℤ) := {z | (e z ∩ st).Nonempty}
  let iC : Set (ι → ℤ) := {z | e z ⊆ st}
  let pC : Set (ι → ℤ) := {z | (fun i ↦ (z i : ℝ)) ∈ st}
  let bC : Set (ι → ℤ) := {z | (e z ∩ frontier st).Nonempty}
  have h5 : Bornology.IsBounded st := by
    obtain ⟨R, hR⟩ := h0.subset_closedBall 0
    refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := t * R)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right, _root_.norm_smul, norm_eq_abs, abs_of_pos o]
    exact mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx) o.le
  have h6 : mC.Finite := by
    obtain ⟨R, hR⟩ := h5.subset_closedBall 0
    refine (Finset.finite_toSet (Fintype.piFinset fun _ : ι ↦ Finset.Icc (⌊-R⌋ - 1) (⌈R⌉ + 1))).subset ?_
    rintro z ⟨x, hxz, hxs⟩; simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]; intro i
    have h7 : |x i| ≤ R := by simpa [norm_eq_abs] using (norm_le_pi_norm x i).trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxs)
    rw [← (v x z).mp hxz i]
    exact ⟨q (by push_cast; linarith [Int.floor_le (-R), Int.le_ceil (x i), (abs_le.mp h7).1]),
      q (by push_cast; linarith [Int.le_ceil R, Int.ceil_lt_add_one (x i), (abs_le.mp h7).2])⟩
  have h8 : mC \ iC ⊆ bC := by
    rintro z ⟨⟨x, hxz, hxs⟩, hnot⟩; by_contra l
    have l' := eq_empty_iff_forall_notMem.mp (not_nonempty_iff_eq_empty.mp l)
    obtain ⟨y, hyz, hys⟩ := not_subset.mp hnot
    obtain ⟨w, _, hwi, hwe⟩ := (convex_pi fun _ _ ↦ convex_Ioc _ _).isPreconnected (interior st) (closure st)ᶜ
      isOpen_interior isClosed_closure.isOpen_compl
      (fun u hu ↦ if huc : u ∈ closure st then Or.inl (by by_contra hui; exact l' u ⟨hu, huc, hui⟩) else Or.inr huc)
      ⟨x, hxz, by by_contra hxi; exact l' x ⟨hxz, subset_closure hxs, hxi⟩⟩
      ⟨y, hyz, fun hyc ↦ if hyi : y ∈ interior st then hys (interior_subset hyi) else l' y ⟨hyz, hyc, hyi⟩⟩
    exact hwe (subset_closure (interior_subset hwi))
  let N : ℕ := ⌈t⌉₊; have g : 0 < N := Nat.ceil_pos.mpr o
  let f (p : Fin m × (Fin (d - 1) → Fin N)) : Finset (ι → ℤ) :=
    let c := t • φ p.1 (fun a ↦ ((p.2 a).1 : ℝ) / N)
    Fintype.piFinset fun i ↦ Finset.Icc (⌊c i⌋ - K) (⌊c i⌋ + K + 1)
  let Fb : Finset (ι → ℤ) := Finset.univ.biUnion f
  have hb : bC ⊆ (Fb : Set (ι → ℤ)) := by
    rintro z ⟨x, hxz, hxfr⟩
    rw [show frontier st = t • frontier s from by simpa [st] using ((Homeomorph.smulOfNeZero t o.ne').image_frontier s).symm] at hxfr
    obtain ⟨y, hyfr, rfl⟩ := hxfr; obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.mp (hcov hyfr)
    let k : Fin (d - 1) → Fin N := fun a ↦ ⟨min ⌊u a * N⌋₊ (N - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt g zero_lt_one)⟩
    let vk : Fin (d - 1) → ℝ := fun a ↦ ((k a).1 : ℝ) / N
    have hc : vk ∈ Icc (0 : Fin (d - 1) → ℝ) 1 :=
      ⟨fun a ↦ by positivity, fun a ↦ (div_le_one (cast_pos.mpr g)).mpr (cast_le.mpr (k a).2.le)⟩
    have hd : dist u vk ≤ 1 / N := by
      rw [dist_pi_le_iff (by positivity)]; intro a
      have he : (0 : ℝ) < N := cast_pos.mpr g; have hf : 0 ≤ u a := hu.1 a; have hg : u a ≤ 1 := hu.2 a
      have hh : 0 ≤ u a * N - (k a).1 ∧ u a * N - (k a).1 ≤ 1 := by
        by_cases hlt : ⌊u a * N⌋₊ ≤ N - 1
        · rw [show ((k a).1 : ℝ) = ⌊u a * N⌋₊ by dsimp [k]; rw [min_eq_left hlt]]
          exact ⟨by linarith [Nat.floor_le (by positivity : 0 ≤ u a * N)], by linarith [Nat.lt_floor_add_one (u a * N)]⟩
        · rw [show ((k a).1 : ℝ) = (N : ℝ) - 1 by dsimp [k]; rw [min_eq_right (by omega : N - 1 ≤ _), cast_sub g, cast_one]]
          have : (N : ℝ) ≤ u a * N := (cast_le.mpr (by omega : N ≤ ⌊u a * N⌋₊)).trans (Nat.floor_le (by positivity))
          constructor <;> nlinarith
      rw [Real.dist_eq, le_div_iff₀ he, ← abs_of_pos he, ← abs_mul, abs_le]; dsimp [vk]
      rw [sub_mul, div_mul_cancel₀ _ he.ne']; constructor <;> linarith
    have hk : dist (t • φ j u) (t • φ j vk) ≤ M := by
      rw [dist_smul₀, Real.norm_of_nonneg o.le]
      calc t * dist (φ j u) (φ j vk) ≤ t * (M * dist u vk) := mul_le_mul_of_nonneg_left ((hφ j).dist_le_mul u hu vk hc) o.le
        _ ≤ t * (M * (1 / N)) := by gcongr
        _ = M * (t / N) := by ring
        _ ≤ M * 1 := by gcongr; exact (div_le_one (cast_pos.mpr g)).mpr (Nat.le_ceil t)
        _ = M := mul_one _
    simp only [Fb, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and]; refine ⟨(j, k), ?_⟩
    simp only [f, Fintype.mem_piFinset, Finset.mem_Icc]; intro i
    have hm : |(t • φ j u) i - (t • φ j vk) i| ≤ M := by rw [← Real.dist_eq]; exact (dist_le_pi_dist _ _ i).trans hk
    rw [← (v _ z).mp hxz i]
    have hn : (M : ℝ) + 1 ≤ K := by dsimp [K]; push_cast; linarith [Nat.le_ceil (M : ℝ)]
    set ci := (t • φ j vk) i
    exact ⟨q (by push_cast; linarith [Int.floor_le ci, Int.le_ceil ((t • φ j u) i), (abs_le.mp hm).1]),
      q (by push_cast; linarith [Int.lt_floor_add_one ci, Int.ceil_lt_add_one ((t • φ j u) i), (abs_le.mp hm).2])⟩
  have ho : (Fb.card : ℝ) ≤ m * ((2 * K + 2 : ℕ) : ℝ) ^ d * 2 ^ (d - 1) * t ^ (d - 1) := by
    have hq (p) : (f p).card = (2 * K + 2) ^ d := by
      rw [Fintype.card_piFinset]; refine (prod_congr rfl fun i _ ↦ ?_).trans (by rw [prod_const, Finset.card_univ]); rw [Int.card_Icc]; omega
    have hr : Fb.card ≤ m * N ^ (d - 1) * (2 * K + 2) ^ d := card_biUnion_le.trans (by simp [hq, Fintype.card_prod])
    have hs : (N : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one o.le]
    calc (Fb.card : ℝ) ≤ m * (N : ℝ) ^ (d - 1) * ((2 * K + 2 : ℕ) : ℝ) ^ d := by exact_mod_cast hr
      _ ≤ m * (2 * t) ^ (d - 1) * ((2 * K + 2 : ℕ) : ℝ) ^ d := by gcongr
      _ = _ := by rw [mul_pow]; ring
  let Fm := h6.toFinset
  let Fi := (h6.subset fun z (hz : z ∈ iC) ↦ ⟨_, n z, hz (n z)⟩).toFinset
  let Fp := (h6.subset fun z (hz : z ∈ pC) ↦ ⟨_, n z, hz⟩).toFinset
  have hv : Fi ⊆ Fp := fun z hz ↦ by simp only [Fi, Fp, Finite.mem_toFinset] at hz ⊢; exact hz (n z)
  have hw : Fp ⊆ Fm := fun z hz ↦ by simp only [Fp, Fm, Finite.mem_toFinset] at hz ⊢; exact ⟨_, n z, hz⟩
  have hy (F : Finset (ι → ℤ)) : volume.real (⋃ z ∈ F, e z) = F.card := by
    rw [measureReal_biUnion_finset (fun _ _ _ _ hne ↦ h3 hne) (fun _ _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
      (fun z _ ↦ by rw [h4 z]; exact ENNReal.one_ne_top)]; simp [Measure.real, h4]
  have q0 : (Fi.card : ℝ) ≤ volume.real st :=
    hy Fi ▸ measureReal_mono (iUnion₂_subset fun z hz ↦ (Finite.mem_toFinset _).mp hz) h5.measure_lt_top.ne
  have q1 : volume.real st ≤ Fm.card :=
    hy Fm ▸ measureReal_mono (fun x hx ↦ mem_biUnion ((Finite.mem_toFinset _).mpr ⟨x, (v x _).mpr fun _ ↦ rfl, hx⟩) ((v x _).mpr fun _ ↦ rfl))
      (ne_of_lt ((measure_biUnion_finset_le Fm e).trans_lt (ENNReal.sum_lt_top.mpr fun z _ ↦ by rw [h4 z]; exact ENNReal.one_lt_top)))
  have q2 : Nat.card {z : ι → ℤ // (fun i ↦ (z i : ℝ)) ∈ st} = Fp.card := by
    rw [← Fintype.card_coe Fp, ← Nat.card_eq_fintype_card]; exact Nat.card_congr (Equiv.subtypeEquivRight fun z ↦ by simp [Fp, pC])
  have q3 : volume.real st = volume.real s * t ^ d := by
    dsimp [st]; rw [Measure.real, Measure.addHaar_smul, Module.finrank_pi, abs_of_pos (pow_pos o _),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm]; rfl
  have q4 : (Fm.card : ℝ) - Fi.card ≤ Fb.card := by
    have h1 := card_sdiff_add_card_eq_card (hv.trans hw)
    have h2 : (Fm \ Fi).card ≤ Fb.card := card_le_card fun z hz ↦ by
      simp only [Finset.mem_sdiff, Fm, Fi, Finite.mem_toFinset] at hz; exact hb (h8 hz)
    have : (Fm.card : ℝ) ≤ (Fb.card : ℝ) + Fi.card := by exact_mod_cast (by omega : Fm.card ≤ Fb.card + Fi.card)
    linarith
  have h1 : (Fi.card : ℝ) ≤ Fp.card := cast_le.mpr (card_le_card hv)
  have h2 : (Fp.card : ℝ) ≤ Fm.card := cast_le.mpr (card_le_card hw)
  rw [q2, ← q3]; exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (q4.trans ho)

section
variable (K : Type*) [Field K] [NumberField K]

lemma nC :
    ∃ (m : ℕ) (M : ℝ≥0) (φ : Fin m → (Fin (card (index K) - 1) → ℝ) → (index K → ℝ)),
      (∀ j, LipschitzOnWith M (φ j) (Icc 0 1)) ∧ frontier ((stdBasis K).equivFunL '' (normLeOne K)) ⊆ ⋃ j, φ j '' Icc 0 1 := by
  classical
  let IP := InfinitePlace K; let d₁ := card (index K) - 1
  let W := {w : IP // w ≠ w₀}; let Wc := {w : IP // IsComplex w}; let Wr := {w : IP // IsReal w}
  have o : ContDiff ℝ 1 (⇑(expMapBasis (K := K))) := by
    rw [show ⇑(expMapBasis (K := K)) = fun x : realSpace K ↦
        Real.exp (x w₀) • fun w : IP ↦ ∏ i : W, w (fundSystem K (equivFinRank.symm i)) ^ x i from funext expMapBasis_apply']
    fun_prop (disch := exact fun x ↦ (InfinitePlace.pos_iff.mpr (by simp)).ne')
  let a (s : Unit ⊕ Unit ⊕ (W × Bool)) (c : W → ℝ) : realSpace K :=
    match s with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl _) => expMapBasis fun w ↦ if hw : w = w₀ then 0 else c ⟨w, hw⟩
    | Sum.inr (Sum.inr (i, b)) =>
      c i • expMapBasis fun w ↦ if hw : w = w₀ then 0 else if (⟨w, hw⟩ : W) = i then (if b then 1 else 0) else c ⟨w, hw⟩
  have z (s) : ContDiff ℝ 1 (a s) := by
    rcases s with _ | _ | ⟨i, b⟩
    · exact contDiff_const
    · exact o.comp (contDiff_pi.mpr fun w ↦ by by_cases hw : w = w₀ <;> [simpa only [dif_pos hw] using contDiff_const; simpa only [dif_neg hw] using contDiff_apply ℝ ℝ _])
    · refine (contDiff_apply ℝ ℝ i).smul (o.comp (contDiff_pi.mpr fun w ↦ ?_))
      by_cases hw : w = w₀
      · simpa only [dif_pos hw] using contDiff_const
      · simp only [dif_neg hw]; by_cases hi : (⟨w, hw⟩ : W) = i <;> [simpa only [if_pos hi] using contDiff_const; simpa only [if_neg hi] using contDiff_apply ℝ ℝ _]
  have h0 : frontier (normAtAllPlaces '' normLeOne K) ⊆ ⋃ s, a s '' Icc 0 1 := by
    rw [normAtAllPlaces_normLeOne_eq_image]
    have h2 : frontier (expMapBasis '' paramSet K) ⊆ expMapBasis '' (closure (paramSet K) \ interior (paramSet K)) ∪ {0} := by
      have h3 : closure (expMapBasis '' paramSet K) ⊆ expMapBasis '' closure (paramSet K) ∪ {0} :=
        compactSet_eq_union K ▸ (isCompact_compactSet K).isClosed.closure_subset_iff.mpr
          ((image_mono subset_closure).trans (expMapBasis_closure_subset_compactSet K))
      have r : IsOpenMap (expMapBasis (K := K)) := fun _ hU ↦ expMapBasis.isOpen_image_of_subset_source hU (by simp [expMapBasis_source])
      refine (sdiff_subset_sdiff h3 (r.image_interior_subset _)).trans ?_
      rw [union_sdiff_distrib, ← image_sdiff (injective_expMapBasis K)]; exact union_subset_union_right _ sdiff_subset
    refine h2.trans (union_subset ?_ (by rintro _ rfl; exact mem_iUnion.mpr ⟨Sum.inl (), 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩))
    rintro _ ⟨y, ⟨hyc, hyni⟩, rfl⟩
    rw [closure_paramSet, mem_univ_pi] at hyc; rw [interior_paramSet, mem_univ_pi] at hyni; push Not at hyni
    obtain ⟨w, hw⟩ := hyni; have l : y w₀ ≤ 0 := by simpa using hyc w₀
    have e (v : IP) (hv : v ≠ w₀) : y v ∈ Icc (0 : ℝ) 1 := by simpa [hv] using hyc v
    by_cases hwe : w = w₀
    · rw [if_pos hwe, mem_Iio, not_lt, hwe] at hw
      have h6 : y w₀ = 0 := le_antisymm l hw
      refine mem_iUnion.mpr ⟨Sum.inr (Sum.inl ()), fun i ↦ y i.1, ⟨fun i ↦ (e i.1 i.2).1, fun i ↦ (e i.1 i.2).2⟩, ?_⟩
      change expMapBasis _ = expMapBasis y; congr 1; funext v; by_cases hv : v = w₀ <;> simp [hv, h6]
    · rw [if_neg hwe, mem_Ioo, not_and_or, not_lt, not_lt] at hw; have h1 := e w hwe
      obtain ⟨b, hb⟩ : ∃ b : Bool, (if b then (1 : ℝ) else 0) = y w :=
        hw.elim (fun h ↦ ⟨false, by simp [le_antisymm h h1.1]⟩) (fun h ↦ ⟨true, by simp [le_antisymm h1.2 h]⟩)
      let i : W := ⟨w, hwe⟩; let c : W → ℝ := fun j ↦ if j = i then Real.exp (y w₀) else y j.1
      refine mem_iUnion.mpr ⟨Sum.inr (Sum.inr (i, b)), c,
        ⟨fun j ↦ by dsimp [c]; split_ifs <;> [exact Real.exp_nonneg _; exact (e j.1 j.2).1],
         fun j ↦ by dsimp [c]; split_ifs <;> [exact Real.exp_le_one_iff.mpr l; exact (e j.1 j.2).2]⟩, ?_⟩
      change c i • expMapBasis _ = expMapBasis y
      rw [show c i = Real.exp (y w₀) by simp [c], expMapBasis_apply'' y]; congr 2; funext v
      by_cases hv : v = w₀
      · simp [hv]
      · simp only [dif_neg hv, if_neg hv]
        by_cases hvi : (⟨v, hv⟩ : W) = i
        · obtain rfl : v = w := Subtype.mk_eq_mk.mp hvi; simp [hvi, hb]
        · simp [c, hvi]
  let Φ : mixedSpace K ≃L[ℝ] (index K → ℝ) := (stdBasis K).equivFunL
  obtain ⟨eqv⟩ : Nonempty (Fin d₁ ≃ W ⊕ Wc) := ⟨Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_unique, d₁, W, Wc, IP]
    rw [card_eq_nrRealPlaces_add_nrComplexPlaces K]
    have : 1 ≤ nrRealPlaces K + nrComplexPlaces K := by rw [← card_eq_nrRealPlaces_add_nrComplexPlaces K]; exact Fintype.card_pos
    change nrRealPlaces K + nrComplexPlaces K * 2 - 1 = (nrRealPlaces K + nrComplexPlaces K - 1) + nrComplexPlaces K; omega)⟩
  let split (c : Fin d₁ → ℝ) : (W → ℝ) × (Wc → ℝ) := (fun j ↦ c (eqv.symm (Sum.inl j)), fun w ↦ c (eqv.symm (Sum.inr w)))
  let G (ε : Wr → Bool) (q : realSpace K × (Wc → ℝ)) : mixedSpace K :=
    (fun w ↦ (if ε w then (1 : ℝ) else -1) * q.1 w.1, fun w ↦ (q.1 w.1 : ℂ) * exp ((2 * π * q.2 w - π) * I))
  let d (p : (Unit ⊕ Unit ⊕ (W × Bool)) × (Wr → Bool)) (c : Fin d₁ → ℝ) : index K → ℝ := Φ (G p.2 (a p.1 (split c).1, (split c).2))
  have h7 : ContDiff ℝ 1 split :=
    ContDiff.prodMk (contDiff_pi.mpr fun _ ↦ contDiff_apply ℝ ℝ _) (contDiff_pi.mpr fun _ ↦ contDiff_apply ℝ ℝ _)
  have u (ε) : ContDiff ℝ 1 (G ε) :=
    let oR := ofRealCLM.contDiff
    ContDiff.prodMk (contDiff_pi.mpr fun w ↦ contDiff_const.mul ((contDiff_apply ℝ ℝ w.1).comp contDiff_fst))
      (contDiff_pi.mpr fun w ↦ (oR.comp ((contDiff_apply ℝ ℝ w.1).comp contDiff_fst)).mul
        (((contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp
          (((contDiff_const.mul (oR.comp ((contDiff_apply ℝ ℝ w).comp contDiff_snd))).sub contDiff_const).mul contDiff_const)))
  have t (p) : ∃ M : ℝ≥0, LipschitzOnWith M (d p) (Icc 0 1) :=
    ((Φ.contDiff.comp ((u p.2).comp (((z p.1).comp contDiff_fst).prodMk contDiff_snd |>.comp h7))).locallyLipschitz.locallyLipschitzOn
      (s := Icc 0 1)).exists_lipschitzOnWith_of_compact isCompact_Icc
  choose Mp hMp using t
  let eFin := Fintype.equivFin ((Unit ⊕ Unit ⊕ (W × Bool)) × (Wr → Bool))
  refine ⟨_, Finset.univ.sup Mp, fun j ↦ d (eFin.symm j), fun j ↦ (hMp _).weaken (Finset.le_sup (Finset.mem_univ _)), ?_⟩
  rw [show frontier (Φ '' normLeOne K) = Φ '' frontier (normLeOne K) from (Φ.toHomeomorph.image_frontier _).symm,
    eFin.symm.surjective.iUnion_comp fun p ↦ d p '' Icc 0 1]
  rintro _ ⟨x, f, rfl⟩
  have f' : normAtAllPlaces x ∈ frontier (normAtAllPlaces '' normLeOne K) := by
    rw [normLeOne_eq_preimage_image K] at f; exact (continuous_normAtAllPlaces K).frontier_preimage_subset _ f
  obtain ⟨s, c', hc', hceq⟩ := mem_iUnion.mp (h0 f')
  let ε : Wr → Bool := fun w ↦ decide (0 ≤ x.1 w)
  let θ (w : Wc) : ℝ := ((x.2 w).arg + π) / (2 * π)
  let c : Fin d₁ → ℝ := fun k ↦ Sum.elim c' θ (eqv k)
  refine mem_iUnion.mpr ⟨(s, ε), c, ⟨fun k ↦ ?_, fun k ↦ ?_⟩, ?_⟩
  · dsimp only [c]; rcases eqv k with j | w
    · exact hc'.1 j
    · exact div_nonneg (by linarith [neg_pi_lt_arg (x.2 w)]) (by positivity)
  · dsimp only [c]; rcases eqv k with j | w
    · exact hc'.2 j
    · change θ w ≤ 1; rw [div_le_one (by positivity)]; linarith [arg_le_pi (x.2 w)]
  · change Φ _ = Φ x; congr 1
    have g : (fun j ↦ c (eqv.symm (Sum.inl j))) = c' := funext fun j ↦ by simp [c]
    refine Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
    · dsimp only [G, split, ε]
      rw [g, show a s c' w.1 = |x.1 w| by rw [hceq, normAtAllPlaces_apply, normAtPlace_apply_of_isReal w.2, ← norm_eq_abs]]
      by_cases hp : 0 ≤ x.1 w
      · simp [hp, abs_of_nonneg hp]
      · simp [hp, abs_of_neg (not_le.mp hp)]
    · dsimp only [G, split]
      rw [g, show c (eqv.symm (Sum.inr w)) = θ w by simp [c],
        show a s c' w.1 = ‖x.2 w‖ by rw [hceq, normAtAllPlaces_apply, normAtPlace_apply_of_isComplex w.2]]
      have n : (2 * π * θ w - π : ℝ) = (x.2 w).arg := by dsimp [θ]; field_simp; ring
      rw [show (2 * (π : ℂ) * (θ w : ℂ) - (π : ℂ)) = ((2 * π * θ w - π : ℝ) : ℂ) by push_cast; ring, n]
      exact norm_mul_exp_arg_mul_I (x.2 w)

lemma cN (n : ℕ) :
    Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm I.1 ≤ n} = ∑ j ∈ Finset.Icc 1 n, Nat.card {I : Ideal (𝓞 K) // absNorm I = j} := by
  rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // absNorm I = 0} by simp [absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ finite_setOfPred_absNorm_eq k)]
  simp [coe_eq_subtype]

lemma dS {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)) s :=
  LSeriesSummable_of_sum_norm_bigO_and_nonneg
    (isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by
      simpa using ((tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n ↦ by
        simp only [comp_apply, cast_le, ← cast_sum, ← cN]))
    (fun _ ↦ cast_nonneg _) zero_le_one hs

lemma wC (C : ClassGroup (𝓞 K)) :
    ∃ κ c : ℝ, ∀ n : ℕ, 1 ≤ n →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // absNorm I.1 ≤ n ∧ mk0 I = C} : ℝ) -
        κ * n| ≤ c * (n : ℝ) ^ (1 - (finrank ℚ K : ℝ)⁻¹) := by
  classical
  let IX := index K; let MS := mixedSpace K; let Id0 := (Ideal (𝓞 K))⁰
  let d := finrank ℚ K; have o : 0 < d := Module.finrank_pos
  have q : card IX = d := by rw [← Module.finrank_eq_card_basis (stdBasis K), mixedEmbedding.finrank]
  let Φ : MS ≃L[ℝ] (IX → ℝ) := (stdBasis K).equivFunL; let D : Set (IX → ℝ) := Φ '' normLeOne K
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  have v : 0 < absNorm J.1 := absNorm_pos_of_nonZeroDivisors J
  let Λ : Submodule ℤ MS := idealLattice K (FractionalIdeal.mk0 K J)
  obtain ⟨bZ⟩ : Nonempty (Basis IX ℤ Λ) :=
    ⟨(Module.Free.chooseBasis ℤ Λ).reindex (Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex ℤ Λ, ZLattice.rank ℝ Λ, mixedEmbedding.finrank, q]))⟩
  let bR := Basis.ofZLatticeBasis ℝ Λ bZ
  let T : (IX → ℝ) ≃ₗ[ℝ] (IX → ℝ) := (Pi.basisFun ℝ IX).equiv (bR.map Φ.toLinearEquiv) (Equiv.refl _)
  let Ts : (IX → ℝ) ≃L[ℝ] (IX → ℝ) := T.symm.toContinuousLinearEquiv
  obtain ⟨m, M, φ, hφ, hcov⟩ := nC K
  obtain ⟨c₀, hlat⟩ := lC (T.symm '' D) (Ts.lipschitz.isBounded_image (Φ.lipschitz.isBounded_image (isBounded_normLeOne K)))
    ⟨m, ‖(Ts : (IX → ℝ) →L[ℝ] (IX → ℝ))‖₊ * M, fun j ↦ Ts ∘ φ j,
      fun j ↦ Ts.lipschitz.lipschitzOnWith.comp (hφ j) (mapsTo_image _ _), by
      change frontier (Ts.toHomeomorph '' D) ⊆ _; rw [← Ts.toHomeomorph.image_frontier D]
      refine (image_mono hcov).trans ?_; rw [image_iUnion]; exact iUnion_mono fun j ↦ by rw [image_comp]; rfl⟩
  let κ₀ := volume.real (T.symm '' D)
  let w : ℝ := Units.torsionOrder K; have k : 0 < w := cast_pos.mpr (Units.torsionOrder_pos K)
  let aJ : ℝ := absNorm J.1; have f : 0 < aJ := cast_pos.mpr v
  refine ⟨κ₀ * aJ / w, c₀ * aJ ^ (1 - (d : ℝ)⁻¹) / w, fun n hn ↦ ?_⟩
  have r : (0 : ℝ) < n := cast_pos.mpr (by omega)
  let t : ℝ := ((n : ℝ) * aJ) ^ ((d : ℝ)⁻¹)
  have p : 1 ≤ t := Real.one_le_rpow (by
    have : (1 : ℝ) ≤ n := one_le_cast.mpr hn; have : (1 : ℝ) ≤ aJ := one_le_cast.mpr v; nlinarith) (by positivity)
  have b : 0 < t := lt_of_lt_of_le zero_lt_one p
  have e : t ^ d = n * aJ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ (cast_ne_zero.mpr o.ne'), Real.rpow_one]
  have h8 : t ^ (card IX - 1) = ((n : ℝ) * aJ) ^ (1 - (d : ℝ)⁻¹) := by
    rw [q, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), cast_sub o, cast_one]
    congr 1; field_simp [cast_ne_zero.mpr o.ne']
  let eZ : (IX → ℤ) ≃ Λ := bZ.equivFun.symm; let E (z : IX → ℤ) : MS := eZ z
  have h9 (z : IX → ℤ) : Φ (E z) = T (fun i ↦ (z i : ℝ)) := by
    have ha : E z = ∑ i, (z i : ℝ) • bR i := by
      have g : eZ z = ∑ i, z i • bZ i := by
        rw [← bZ.sum_repr (eZ z)]; exact sum_congr rfl fun i _ ↦ by rw [show bZ.repr (eZ z) i = z i from congrFun (bZ.equivFun.apply_symm_apply z) i]
      rw [show E z = ((eZ z : Λ) : MS) from rfl, g, AddSubmonoidClass.coe_finsetSum]
      exact sum_congr rfl fun i _ ↦ by simp only [bR, Basis.ofZLatticeBasis_apply, AddSubgroupClass.coe_zsmul, Int.cast_smul_eq_zsmul ℝ]
    rw [ha, map_sum]
    conv_rhs => rw [show (fun i ↦ (z i : ℝ)) = ∑ i, (z i : ℝ) • Pi.basisFun ℝ IX i by ext j; simp [IX, Pi.basisFun_apply, Finset.sum_apply, Pi.single_apply], map_sum]
    exact sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul]; congr 1; rw [Basis.equiv_apply]; rfl
  have l (z : IX → ℤ) : (fun i ↦ (z i : ℝ)) ∈ t • (T.symm '' D) ↔ E z ∈ fundamentalCone K ∧ mixedEmbedding.norm (E z) ≤ n * aJ := by
    have u : (fun i ↦ (z i : ℝ)) ∈ t • (T.symm '' D) ↔ T (fun i ↦ (z i : ℝ)) ∈ t • D :=
      ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, by simpa [map_smul] using congrArg T h⟩,
       fun ⟨x, hx, h⟩ ↦ ⟨T.symm x, ⟨x, hx, rfl⟩, by dsimp only at h ⊢; rw [← map_smul T.symm, h, LinearEquiv.symm_apply_apply]⟩⟩
    rw [u, ← h9 z, show t • D = Φ '' (t • normLeOne K) by ext y; simp [D, mem_smul_set], Φ.injective.mem_set_image]
    refine ⟨fun ⟨x, hx, hxe⟩ ↦ ?_, fun ⟨hc, hn'⟩ ↦ ?_⟩
    · rw [← hxe, mixedEmbedding.norm_smul, abs_of_pos b]
      exact ⟨(smul_mem_iff_mem b.ne').mpr hx.1, (mul_le_mul_of_nonneg_left hx.2 (by positivity)).trans_eq (by rw [mul_one]; exact e)⟩
    · refine ⟨t⁻¹ • E z, ⟨(smul_mem_iff_mem (inv_ne_zero b.ne')).mpr hc, ?_⟩, smul_inv_smul₀ b.ne' _⟩
      change mixedEmbedding.norm (t⁻¹ • E z) ≤ 1
      rw [mixedEmbedding.norm_smul, abs_of_pos (inv_pos.mpr b), inv_pow, show t ^ finrank ℚ K = n * aJ from e]
      exact (inv_mul_le_iff₀ (mul_pos r f)).mpr (by linarith)
  let Y := {z : IX → ℤ // (fun i ↦ (z i : ℝ)) ∈ t • (T.symm '' D)}
  let Nc := Nat.card {I : Id0 // absNorm I.1 ≤ n ∧ mk0 I = C}; let Nl := Nat.card Y
  have s : (Nc : ℝ) = Nl / w := by
    have g : Nc = Nat.card {I : Id0 // J.1 ∣ I.1 ∧ Submodule.IsPrincipal I.1 ∧ absNorm I.1 ≤ (n : ℝ) * aJ} := by
      simp_rw [← nonZeroDivisors_dvd_iff_dvd_coe]
      refine Nat.card_congr (((Equiv.dvd J).subtypeEquiv fun I ↦ ?_).trans (Equiv.subtypeSubtypeEquivSubtypeInter (fun I : Id0 ↦ J ∣ I) _))
      rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)]
      simp_rw [Equiv.dvd_apply, Submonoid.coe_mul, ← Submonoid.mul_def, _root_.map_mul, hJ, inv_mul_eq_one, cast_mul, aJ, eq_comm, and_comm, and_congr_left_iff]
      intro _; rw [mul_comm (absNorm J.1 : ℝ), mul_le_mul_iff_of_pos_right f, cast_le]
    have h3 : Nat.card {a : idealSet K J // mixedEmbedding.norm (a : MS) ≤ n * aJ} = Nl :=
      Nat.card_congr (Equiv.ofBijective (fun x : {a : idealSet K J // mixedEmbedding.norm (a : MS) ≤ n * aJ} ↦
        ⟨eZ.symm ⟨x.1.1, by
          obtain ⟨_, y, hyJ, hy⟩ := mem_idealSet.mp x.1.2
          exact (mem_idealLattice K (FractionalIdeal.mk0 K J)).mpr ⟨(y : K), by rw [FractionalIdeal.coe_mk0]; exact ⟨y, hyJ, rfl⟩, hy⟩⟩,
          (l _).mpr (by simp only [E, Equiv.apply_symm_apply]; exact ⟨(mem_idealSet.mp x.1.2).1, x.2⟩)⟩)
        ⟨fun _ _ h ↦ ext (ext (by simpa only [E, Equiv.apply_symm_apply] using congrArg (fun y : Y ↦ E y.1) h)),
         fun ⟨z, hz⟩ ↦ by
          obtain ⟨hc, hn'⟩ := (l z).mp hz
          obtain ⟨_, hyJ, hy⟩ := (mem_idealLattice K (FractionalIdeal.mk0 K J)).mp (eZ z).2
          rw [FractionalIdeal.coe_mk0] at hyJ; obtain ⟨y, hyJ', rfl⟩ := hyJ
          exact ⟨⟨⟨_, mem_idealSet.mpr ⟨hc, y, hyJ', hy⟩⟩, hn'⟩, ext (eZ.symm_apply_apply z)⟩⟩)
    exact eq_div_of_mul_eq k.ne' (by rw [g, ← h3]; dsimp [w]; rw [← cast_mul, card_isPrincipal_dvd_norm_le (K := K) (J := J) (n * aJ)])
  have hlt := hlat t p; rw [q, e] at hlt; rw [← q, h8, Real.mul_rpow r.le f.le] at hlt
  change |(Nc : ℝ) - κ₀ * aJ / w * n| ≤ _
  rw [s, show (Nl : ℝ) / w - κ₀ * aJ / w * n = (Nl - κ₀ * (n * aJ)) / w by ring, abs_div, abs_of_pos k]
  exact (div_le_div_of_nonneg_right hlt k.le).trans_eq (by ring)

theorem dR :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G {s | 1 - (finrank ℚ K : ℝ)⁻¹ < s.re} ∧
      ∀ s : ℂ, 1 < s.re → G s = dedekindZeta K s - dedekindZeta_residue K / (s - 1) := by
  classical
  let d := finrank ℚ K; have o : 0 < d := Module.finrank_pos
  let Id0 := (Ideal (𝓞 K))⁰; let CG := ClassGroup (𝓞 K)
  choose κ c hκc using wC K
  let κt : ℝ := ∑ C : CG, κ C; let ct : ℝ := ∑ C : CG, c C
  let g (n : ℕ) : ℝ := Nat.card {I : Id0 // absNorm I.1 ≤ n}
  have q (n : ℕ) (hn : 1 ≤ n) : |g n - κt * n| ≤ ct * (n : ℝ) ^ (1 - (d : ℝ)⁻¹) := by
    have v : g n = ∑ C : CG, (Nat.card {I : Id0 // absNorm I.1 ≤ n ∧ mk0 I = C} : ℝ) := by
      have : Fintype {I : Id0 // absNorm I.1 ≤ n} := @Fintype.ofFinite _ (finite_setOfPred_absNorm_le₀ n)
      let e (C : CG) := Equiv.subtypeSubtypeEquivSubtypeInter (fun I : Id0 ↦ absNorm I.1 ≤ n) (fun I ↦ mk0 I = C)
      simp_rw [g, ← Nat.card_congr (e _), Nat.card_eq_fintype_card, Fintype.subtype_card, ← cast_sum]
      exact congrArg Nat.cast (Finset.card_eq_sum_card_fiberwise
        (f := fun I : {I : Id0 // absNorm I.1 ≤ n} ↦ mk0 I.1) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _))
    rw [v, show κt * n = ∑ C : CG, κ C * n by simp [κt, sum_mul], ← sum_sub_distrib,
      show ct * (n : ℝ) ^ (1 - (d : ℝ)⁻¹) = ∑ C : CG, c C * (n : ℝ) ^ (1 - (d : ℝ)⁻¹) by simp [ct, sum_mul]]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun C _ ↦ hκc C n hn)
  have hκe : κt = dedekindZeta_residue K := tendsto_nhds_unique (by
    have z : Tendsto (fun n : ℕ ↦ g n / n - κt) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using ((tendsto_rpow_neg_atTop (inv_pos.mpr (cast_pos.mpr o))).comp tendsto_natCast_atTop_atTop).const_mul ct)
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h : (0 : ℝ) < n := cast_pos.mpr (by omega)
      rw [norm_eq_abs, show g n / n - κt = (g n - κt * n) / n by field_simp [h.ne'], abs_div, abs_of_pos h]
      exact (div_le_div_of_nonneg_right (q n hn) h.le).trans_eq (by
        rw [mul_div_assoc, Real.rpow_sub h, Real.rpow_one, div_right_comm, div_self h.ne', one_div, Real.rpow_neg h.le])
    simpa only [zero_add] using (z.add_const κt).congr fun _ ↦ sub_add_cancel _ _)
    (by simpa only [comp_def, cast_le, dedekindZeta_residue, g] using (tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop)
  let a (n : ℕ) : ℂ := Nat.card {I : Ideal (𝓞 K) // absNorm I = n}
  let κc : ℂ := dedekindZeta_residue K; let b : ℕ → ℂ := a - κc • (1 : ℕ → ℂ)
  obtain ⟨G, hG, hEq⟩ := cS b (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast o : (1 : ℝ) ≤ d))) (IsBigO.of_bound ct (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have k (j : ℕ) : b j = a j - κc := by simp [b]
    simp only [k, a, κc, sum_sub_distrib, sum_const, nsmul_eq_mul, ← cast_sum, ← cN K n]
    rw [Nat.card_Icc, Nat.add_sub_cancel, ← ofReal_natCast, ← ofReal_natCast, ← ofReal_mul, ← ofReal_sub,
      norm_real, norm_eq_abs, norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg _), mul_comm (n : ℝ), ← hκe]
    exact q n hn))
  refine ⟨fun s ↦ G s + κc * riemannZeta₀ s, fun s hs ↦ (hG s hs).add (analyticAt_const.mul (differentiable_riemannZeta₀.analyticAt s)), fun s hs ↦ ?_⟩
  have ha := dS K hs; have hc := (LSeriesSummable_one_iff.mpr hs).smul κc
  change G s + κc * riemannZeta₀ s = _
  rw [hEq s ((sub_lt_self _ (inv_pos.mpr (cast_pos.mpr o))).trans hs) (ha.sub hc)]
  change LSeries (a - κc • (1 : ℕ → ℂ)) s + κc * riemannZeta₀ s = LSeries a s - κc / (s - 1)
  rw [LSeries_sub ha hc, LSeries_smul, LSeries_one_eq_riemannZeta hs, riemannZeta_eq_inv_sub_add (fun e ↦ by simp [e] at hs), div_eq_mul_inv]; ring

end

end W
end
end

noncomputable section

namespace Z

open MeasureTheory NumberField Ideal Filter Polynomial Set Finset Asymptotics
open Complex hiding log
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_pow vonMangoldt_apply_prime vonMangoldt_le_log)
open Module (finrank)
open Chebyshev (theta psi psi_eq_sum_Icc)
open LSeries (term logMul)
open Real (norm_eq_abs log log_pos log_nonneg log_pow exp_pos pi_pos)
open Subtype (ext)
open Algebra (adjoin)
open Nat (primesLE primesBelow mem_primesLE cast_pos cast_le cast_sub cast_one cast_mul cast_sum cast_nonneg cast_ne_zero cast_pow cast_add)
open scoped Topology ENNReal NNReal nonZeroDivisors ArithmeticFunction.vonMangoldt
abbrev ιR (R : Type*) [Ring R] := Int.castRingHom R

def sD (f : ℚ[X]) : ℕ := finrank ℚ f.SplittingField
open scoped Classical in def pC (P : ℕ → Prop) (x : ℝ) : ℝ := (((primesBelow ⌈x⌉₊).filter P).card : ℝ)

lemma mIm {R S : Type*} [Ring R] [Ring S] (f : ℤ[X]) (i : R →+* S) : (f.map (ιR R)).map i = f.map (ιR S) := by
  rw [Polynomial.map_map]; exact congrArg f.map (Subsingleton.elim _ _)

lemma fG {ι : Type*} (g : ι → ℂ) (c : ∀ i, ‖g i‖ < 1) (s : Finset ι) :
    (Summable fun e : {i // i ∈ s} → ℕ ↦ ‖∏ i ∈ s.attach, g i.1 ^ e i‖) ∧
      HasSum (fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) (∏ i ∈ s, (1 - g i)⁻¹) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    exact ⟨by convert (hasSum_unique (fun _ : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ (1 : ℝ))).summable using 1; ext; simp,
      by convert hasSum_unique (fun _ : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ (1 : ℂ)) using 1; ext; simp⟩
  | insert a s ha ih =>
    obtain ⟨ihs, ihh⟩ := ih; rw [Finset.prod_insert ha]
    let b : ({i // i ∈ insert a s} → ℕ) ≃ ℕ × ({i // i ∈ s} → ℕ) :=
      ((Finset.subtypeInsertEquivOption ha).arrowCongr (Equiv.refl ℕ)).trans Equiv.piOptionEquivProd
    let F (n : ℕ) := g a ^ n; let G (e : {i // i ∈ s} → ℕ) := ∏ i ∈ s.attach, g i.1 ^ e i
    have o (e : {i // i ∈ insert a s} → ℕ) : ∏ i ∈ (insert a s).attach, g i.1 ^ e i = F (b e).1 * G (b e).2 := by
      change ∏ i ∈ (insert a s).attach, g i.1 ^ e i = g a ^ e ⟨a, mem_insert_self a s⟩ * ∏ i ∈ s.attach, g i.1 ^ e ⟨i.1, mem_insert_of_mem i.2⟩
      rw [attach_insert, Finset.prod_insert, prod_image (fun _ _ _ _ h ↦ ext (Subtype.mk.inj h))]
      simpa only [Finset.mem_image, mem_attach, Subtype.mk.injEq, true_and, Subtype.exists, exists_prop, exists_eq_right] using ha
    have q : Summable (fun n ↦ ‖F n‖) := by simp_rw [F, norm_pow]; exact summable_geometric_of_lt_one (norm_nonneg _) (c a)
    exact ⟨(show _ = (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦ ‖F x.1 * G x.2‖) ∘ b from funext fun e ↦ congrArg norm (o e)) ▸
        b.summable_iff.mpr (Summable.mul_norm (f := F) (g := G) q ihs),
      (show _ = (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦ F x.1 * G x.2) ∘ b from funext o) ▸
        b.hasSum_iff.mpr (HasSum.mul (f := F) (g := G) (hasSum_geometric_of_norm_lt_one (c a)) ihh (summable_mul_of_summable_norm q ihs))⟩

lemma cT (S : ℕ → Prop) [DecidablePred S] (c : ℝ)
    (f : Tendsto (fun x : ℝ ↦ (∑ p ∈ (primesLE ⌊x⌋₊).filter S, log p) / x) atTop (𝓝 c)) :
    Tendsto (fun x : ℝ ↦ (((primesBelow ⌈x⌉₊).filter S).card : ℝ) * log x / x) atTop (𝓝 c) := by
  obtain ⟨K, hK⟩ := Chebyshev.primeCounting_sub_theta_div_log_isBigO.exists_pos
  have low := f.sub (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero); rw [sub_zero] at low
  have high := f.add ((tendsto_const_nhds (x := K)).div_atTop Real.tendsto_log_atTop); rw [add_zero] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    let U := (primesLE ⌊x⌋₊).filter S; let V := (primesBelow ⌈x⌉₊).filter S
    have d : (U.card : ℝ) ≤ V.card + 1 := by
      exact_mod_cast (Finset.card_le_card (s := U) (t := insert ⌊x⌋₊ V) fun p hp ↦ by
        obtain ⟨h1, h2⟩ := mem_filter.mp hp; obtain ⟨hle, hp'⟩ := mem_primesLE.mp h1
        rcases hle.eq_or_lt with rfl | hlt
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨hlt.trans_le (Nat.floor_le_ceil x), hp'⟩, h2⟩)).trans (card_insert_le ..)
    have b : (∑ p ∈ U, log p) ≤ U.card * log x :=
      (sum_le_sum fun p hp ↦ by
        obtain ⟨hle, hp'⟩ := mem_primesLE.mp (mem_filter.mp hp).1
        exact Real.log_le_log (cast_pos.mpr hp'.pos) ((Nat.le_floor_iff (by linarith)).mp hle)).trans (by simp)
    change (∑ p ∈ U, log p) / x - log x / x ≤ V.card * log x / x
    rw [← sub_div]; exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_right d (log_nonneg hx.le)]) (by linarith)
  · filter_upwards [eventually_gt_atTop (1 : ℝ), hK.2.bound] with x hx hKx
    let P := primesLE ⌊x⌋₊; let U := P.filter S; let V := (primesBelow ⌈x⌉₊).filter S
    have d : (V.card : ℝ) ≤ U.card := by
      exact_mod_cast Finset.card_le_card (s := V) (t := U) fun p hp ↦ by
        obtain ⟨h, hS⟩ := mem_filter.mp hp; obtain ⟨hlt, pp⟩ := Nat.mem_primesBelow.mp h
        exact mem_filter.mpr ⟨mem_primesLE.mpr ⟨by have := Nat.ceil_le_floor_add_one x; omega, pp⟩, hS⟩
    have e : (U.card : ℝ) * log x - ∑ p ∈ U, log p ≤ (⌊x⌋₊.primeCounting : ℝ) * log x - theta x := by
      have b : ∑ p ∈ U, (log x - log p) ≤ ∑ p ∈ P, (log x - log p) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset S P) fun p hp _ ↦ by
          obtain ⟨hle, hp'⟩ := mem_primesLE.mp hp
          exact sub_nonneg.mpr (Real.log_le_log (cast_pos.mpr hp'.pos) ((Nat.le_floor_iff (by linarith)).mp hle))
      simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, P, Nat.primesLE_card_eq_primeCounting] at b; simpa [Chebyshev.theta_eq_sum_primesLE] using b
    have lx := log_pos hx; have a : 0 < x := by linarith
    have hd := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by
      simpa [norm_eq_abs, abs_of_pos a, abs_of_pos (div_pos a (sq_pos_of_pos lx))] using hKx)) lx.le
    rw [show ((⌊x⌋₊.primeCounting : ℝ) - theta x / log x) * log x = (⌊x⌋₊.primeCounting : ℝ) * log x - theta x by field_simp,
      show K * (x / log x ^ 2) * log x = K / log x * x by field_simp] at hd
    change (V.card : ℝ) * log x / x ≤ (∑ p ∈ U, log p) / x + K / log x
    rw [div_le_iff₀ a, add_mul, div_mul_cancel₀ _ a.ne']; linarith [mul_le_mul_of_nonneg_right d lx.le]

abbrev NZ (K : Type*) [Field K] [NumberField K] := {I : Ideal (𝓞 K) // I ≠ ⊥}
abbrev PI (K : Type*) [Field K] [NumberField K] := {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}
def pN (K : Type*) [Field K] [NumberField K] (u : PI K × ℕ) : ℕ := absNorm u.1.1 ^ (u.2 + 1)

section
variable {K : Type*} [Field K] [NumberField K]

lemma n2 (P : PI K) : 2 ≤ absNorm P.1 := by
  have : absNorm P.1 ≠ 0 := fun h ↦ P.2.2 (absNorm_eq_zero_iff.mp h)
  have : absNorm P.1 ≠ 1 := fun h ↦ P.2.1.ne_top (absNorm_eq_one_iff.mp h); omega

lemma cL {s : ℂ} (a : 1 < s.re) (P : PI K) : ‖(absNorm P.1 : ℂ) ^ (-s)‖ < 1 := by
  have h2 := n2 P; rw [norm_natCast_cpow_of_pos (by omega), neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h2.trans_lt' one_lt_two) (by linarith)

lemma pG (u : PI K × ℕ) : 2 ≤ pN K u := (n2 u.1).trans (Nat.le_self_pow (by omega) _)

lemma pM (u : PI K × ℕ) : (pN K u).minFac = absNorm (under ℤ u.1.1) := by
  have : u.1.1.IsPrime := u.1.2.1; have : NeZero u.1.1 := ⟨u.1.2.2⟩
  rw [pN, Nat.pow_minFac (by omega), ← pow_inertiaDeg (absNorm (under ℤ u.1.1)) u.1.1,
    (Nat.absNorm_under_prime u.1.1).pow_minFac (u.1.1.inertiaDeg_pos ℤ).ne']

end

section
variable (K : Type*) [Field K] [NumberField K]

lemma hN {s : ℂ} (d : 1 < s.re) :
    HasSum (fun I : NZ K ↦ (absNorm I.1 : ℂ) ^ (-s)) (dedekindZeta K s) := by
  classical
  let c (n : ℕ) : ℕ := Nat.card {I : NZ K // absNorm I.1 = n}
  have o : c 0 = 0 := Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨⟨I, hI⟩, h⟩ ↦ hI (absNorm_eq_zero_iff.mp h)⟩)
  have a (n : ℕ) : term (fun k ↦ (Nat.card {I : Ideal (𝓞 K) // absNorm I = k} : ℂ)) s n = (c n : ℂ) * (n : ℂ) ^ (-s) := by
    simp only [term]; split_ifs with hn
    · subst hn; simp [o]
    · rw [cpow_neg, div_eq_mul_inv]; congr 1
      exact_mod_cast Nat.card_congr (Equiv.mk
        (fun x : {I : Ideal (𝓞 K) // absNorm I = n} ↦ (⟨⟨x.1, fun h ↦ hn (by have hI := x.2; rw [h, absNorm_bot] at hI; exact hI.symm)⟩, x.2⟩ : {I : NZ K // absNorm I.1 = n}))
        (fun x ↦ ⟨x.1.1, x.2⟩) (fun _ ↦ rfl) (fun _ ↦ rfl))
  have q : Summable fun n : ℕ ↦ ‖(c n : ℂ) * (n : ℂ) ^ (-s)‖ := ((W.dS K d).congr a).norm
  have v (n : ℕ) : Finite {I : NZ K // absNorm I.1 = n} :=
    Set.Finite.to_subtype <| Set.Finite.of_finite_image (f := fun I : NZ K ↦ I.1)
      ((finite_setOfPred_absNorm_eq (S := 𝓞 K) n).subset (by rintro _ ⟨⟨I, _⟩, rfl, rfl⟩; rfl)) (fun _ _ _ _ ↦ ext)
  set e := Equiv.sigmaFiberEquiv (fun I : NZ K ↦ absNorm I.1)
  have z : Summable fun I : NZ K ↦ ‖(absNorm I.1 : ℂ) ^ (-s)‖ := by
    rw [← e.summable_iff]
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun n ↦ by have := v n; exact Summable.of_finite, q.congr fun n ↦ ?_⟩
    rw [tsum_congr fun y ↦ by rw [show e ⟨n, y⟩ = y.1 from rfl, y.2], tsum_const, nsmul_eq_mul, norm_mul, norm_natCast]
  have b : (∑' I : NZ K, (absNorm I.1 : ℂ) ^ (-s)) = dedekindZeta K s := by
    have hsσ : Summable fun p : Σ n, {I : NZ K // absNorm I.1 = n} ↦ (absNorm (e p).1 : ℂ) ^ (-s) :=
      (e.summable_iff (f := fun I : NZ K ↦ (absNorm I.1 : ℂ) ^ (-s))).mpr z.of_norm
    rw [← e.tsum_eq (fun I : NZ K ↦ (absNorm I.1 : ℂ) ^ (-s)), hsσ.tsum_sigma]
    exact (tsum_congr fun n ↦ by rw [tsum_congr fun y ↦ by rw [show e ⟨n, y⟩ = y.1 from rfl, y.2], tsum_const, nsmul_eq_mul]).trans
      (tsum_congr fun n ↦ (a n).symm)
  exact b ▸ z.of_norm.hasSum

open UniqueFactorizationMonoid in
theorem zP {s : ℂ} (u : 1 < s.re) :
    dedekindZeta K s = ∏' P : PI K, (1 - (absNorm P.1 : ℂ) ^ (-s))⁻¹ := by
  classical
  let D (𝔞 : NZ K) : ℂ := (absNorm 𝔞.1 : ℂ) ^ (-s); let aP (P : PI K) : ℂ := (absNorm P.1 : ℂ) ^ (-s)
  let b (S : Finset (PI K)) (e : S →₀ ℕ) : NZ K := ⟨∏ P ∈ S.attach, P.1.1 ^ e P, prod_ne_zero_iff.mpr fun P _ ↦ pow_ne_zero _ P.1.2.2⟩
  have o : Summable fun 𝔞 : NZ K ↦ ‖D 𝔞‖ := (hN K u).summable.norm
  have q (P Q : PI K) (n : ℕ) : factorization (P.1 ^ n) Q.1 = if Q = P then n else 0 := by
    rw [factorization_pow, Finsupp.smul_apply, smul_eq_mul, factorization_eq_count,
      normalizedFactors_irreducible (prime_of_isPrime P.2.2 P.2.1).irreducible, normalize_eq, Multiset.count_singleton]
    split_ifs <;> simp_all [Subtype.ext_iff]
  have v (S : Finset (PI K)) : Function.Injective (b S) := fun e e' h ↦ by
    have d (e : S →₀ ℕ) (Q : S) : factorization (b S e).1 Q.1.1 = e Q := by
      have f (T : Finset S) : factorization (∏ P ∈ T, P.1.1 ^ e P) Q.1.1 = ∑ P ∈ T, factorization (P.1.1 ^ e P) Q.1.1 := by
        induction T using Finset.induction with
        | empty => rw [Finset.prod_empty, sum_empty, factorization_one, Finsupp.coe_zero, Pi.zero_apply]
        | insert a t ha ih =>
          rw [prod_insert ha, sum_insert ha, factorization_mul (pow_ne_zero _ a.1.2.2)
            (prod_ne_zero_iff.mpr fun P _ ↦ pow_ne_zero _ P.1.2.2), Finsupp.add_apply, ih]
      change factorization (∏ P ∈ S.attach, P.1.1 ^ e P) Q.1.1 = e Q
      rw [f S.attach]; simp_rw [q]
      rw [sum_eq_single Q (fun _ _ hb ↦ if_neg fun h ↦ hb (ext h.symm)) (fun h ↦ absurd (mem_attach S Q) h)]; simp
    ext Q; rw [← d e Q, ← d e' Q, h]
  have r (S : Finset (PI K)) (𝔞 : NZ K) (hsupp : ∀ p ∈ normalizedFactors 𝔞.1, ∃ P ∈ S, P.1 = p) : 𝔞 ∈ range (b S) := by
    let nf := normalizedFactors 𝔞.1
    refine ⟨Finsupp.onFinset S.attach (fun P ↦ nf.count P.1.1) (by simp), ext ?_⟩
    change (∏ P ∈ S.attach, P.1.1 ^ nf.count P.1.1) = 𝔞.1
    rw [show (∏ P ∈ S.attach, P.1.1 ^ nf.count P.1.1) = ∏ p ∈ S.image (·.1), p ^ nf.count p by
        rw [prod_image (fun _ _ _ _ h ↦ ext h), ← prod_attach S],
      ← prod_subset (s₁ := nf.toFinset)
        (fun p hp ↦ by obtain ⟨P, hPS, rfl⟩ := hsupp p (Multiset.mem_toFinset.mp hp); exact mem_image.mpr ⟨P, hPS, rfl⟩)
        (fun p _ hp ↦ by rw [Multiset.count_eq_zero_of_notMem (Multiset.mem_toFinset.not.mp hp), pow_zero])]
    conv_rhs => rw [← finprod_pow_count_eq_of_subsingleton_units 𝔞.2]
    exact (finprod_eq_finsetProd_of_mulSupport_subset _ fun p hp ↦ by
      rw [mem_coe, Multiset.mem_toFinset]; by_contra hc; simp [Function.mem_mulSupport, Multiset.count_eq_zero_of_notMem hc] at hp).symm
  have l (S : Finset (PI K)) : (∏ P ∈ S, (1 - aP P)⁻¹) = ∑' 𝔞 : range (b S), D 𝔞.1 := by
    have k (T : Finset S) (m : S → ℕ) : (∏ i ∈ T, (m i : ℂ) ^ (-s)) = ((∏ i ∈ T, m i : ℕ) : ℂ) ^ (-s) := by
      induction T using Finset.induction with
      | empty => simp
      | insert a t ha ih => rw [prod_insert ha, prod_insert ha, ih, cast_mul, natCast_mul_natCast_cpow]
    have j' : HasSum (fun e : S →₀ ℕ ↦ D (b S e)) (∏ P ∈ S, (1 - aP P)⁻¹) := by
      refine ((Finsupp.equivFunOnFinite (α := S) (M := ℕ)).hasSum_iff.mpr (fG aP (cL u) S).2).congr_fun fun e ↦ ?_
      simp only [Function.comp_apply, Finsupp.equivFunOnFinite_apply, D, b, aP]
      rw [map_prod, ← k S.attach (fun P ↦ absNorm (P.1.1 ^ e P))]
      exact prod_congr rfl fun P _ ↦ by rw [map_pow, cast_pow, ← cpow_nat_mul, ← natCast_cpow_natCast_mul]
    rw [← j'.tsum_eq, tsum_range D (v S)]
  let c {𝔞 : NZ K} {p} (hp : p ∈ normalizedFactors 𝔞.1) : PI K :=
    ⟨p, isPrime_of_prime (prime_of_normalized_factor p hp), (prime_of_normalized_factor p hp).ne_zero⟩
  let pf (𝔞 : NZ K) : Finset (PI K) := (normalizedFactors 𝔞.1).toFinset.attach.map
    ⟨fun p : {x // x ∈ (normalizedFactors 𝔞.1).toFinset} ↦ c (Multiset.mem_toFinset.mp p.2),
     fun _ _ h ↦ ext (congrArg (fun x : PI K ↦ x.1) h)⟩
  symm; rw [← (hN K u).tsum_eq]; refine HasProd.tprod_eq ?_
  rw [HasProd, SummationFilter.unconditional, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨F, hF⟩ := ((tendsto_tsum_compl_atTop_zero (fun 𝔞 ↦ ‖D 𝔞‖)).eventually (gt_mem_nhds hε)).exists
  refine ⟨F.biUnion pf, fun S hS ↦ ?_⟩
  have g (𝔞 : NZ K) (h𝔞F : 𝔞 ∈ F) : 𝔞 ∈ range (b S) := r S 𝔞 fun p hp ↦
    ⟨c hp, hS (mem_biUnion.mpr ⟨𝔞, h𝔞F, mem_map.mpr ⟨⟨p, Multiset.mem_toFinset.mpr hp⟩, mem_attach _ _, rfl⟩⟩), rfl⟩
  rw [dist_eq_norm, l S, ← (o.of_norm.tsum_subtype_add_tsum_subtype_compl _), sub_add_cancel_left, norm_neg]
  refine (norm_tsum_le_tsum_norm (o.subtype _)).trans_lt (lt_of_le_of_lt ?_ hF)
  exact (o.subtype _).tsum_le_tsum_of_inj
    (fun 𝔞 : ↥(range (b S))ᶜ ↦ (⟨𝔞.1, fun h ↦ 𝔞.2 (g 𝔞.1 h)⟩ : {x // x ∉ F}))
    (fun _ _ h ↦ ext (congrArg (fun z : {x // x ∉ F} ↦ z.1) h)) (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) (o.subtype _)

lemma sL {s : ℂ} (hs : 1 < s.re) :
    Summable (fun P : PI K ↦ -Complex.log (1 - (absNorm P.1 : ℂ) ^ (-s))) :=
  ((hN K hs).summable.comp_injective (i := fun P : PI K ↦ (⟨P.1, P.2.2⟩ : NZ K))
    fun _ _ h ↦ ext (congrArg (fun J : NZ K ↦ J.1) h)).clog_one_sub.neg

lemma zE {s : ℂ} (b : 1 < s.re) :
    dedekindZeta K s = exp (∑' P : PI K, -Complex.log (1 - (absNorm P.1 : ℂ) ^ (-s))) := by
  have a (P : PI K) : 1 - (absNorm P.1 : ℂ) ^ (-s) ≠ 0 := fun h ↦ by
    have hh := cL b P; rw [← sub_eq_zero.mp h, norm_one] at hh; exact hh.false
  simpa only [zP K b, Function.comp_apply, exp_neg, exp_log (a _)] using (sL K b).hasSum.cexp.tprod_eq

def iM (n : ℕ) : ℝ := ∑' u : {u : PI K × ℕ // pN K u = n}, log (absNorm u.1.1.1)
lemma iN (n : ℕ) : 0 ≤ iM K n := tsum_nonneg fun u ↦ log_nonneg (by exact_mod_cast (n2 u.1.1).trans' (by decide : 1 ≤ 2))
lemma i0 {n : ℕ} (a : n < 2) : iM K n = 0 := by
  have : IsEmpty {u : PI K × ℕ // pN K u = n} := ⟨fun u ↦ by have := pG u.1; omega⟩; exact tsum_empty

lemma iL (n : ℕ) : iM K n ≤ finrank ℚ K * vonMangoldt n := by
  classical
  let T := {u : PI K × ℕ // pN K u = n}
  by_cases ht : Nonempty T
  swap
  · have : IsEmpty T := not_nonempty_iff.mp ht; rw [iM, tsum_empty]; exact mul_nonneg (cast_nonneg _) vonMangoldt_nonneg
  let u₀ := Classical.choice ht; let p := n.minFac
  have a (u : T) : p = absNorm (under ℤ u.1.1.1) := by simpa only [u.2] using pM u.1
  have a' : p.Prime := by have : u₀.1.1.1.IsPrime := u₀.1.1.2.1; have : NeZero u₀.1.1.1 := ⟨u₀.1.1.2.2⟩; rw [a u₀]; exact Nat.absNorm_under_prime _
  have : Fact p.Prime := ⟨a'⟩; have : (span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  let B := (span {(p : ℤ)}).primesOver (𝓞 K)
  let inc (u : T) : B := ⟨u.1.1.1, u.1.1.2.1, by change u.1.1.1.LiesOver (span {(p : ℤ)}); rw [a u]; infer_instance⟩
  have b : Function.Injective inc := by
    rintro ⟨⟨P, i⟩, b⟩ ⟨⟨Q, j⟩, hj⟩ e
    obtain rfl : P = Q := ext (congrArg (fun J : B ↦ J.1) e)
    have := Nat.pow_right_injective (n2 P) (b.trans hj.symm); congr 2; omega
  have : Finite T := Finite.of_injective inc b
  have o (u : T) : p ^ u.1.1.1.inertiaDeg ℤ = absNorm u.1.1.1 := by have : u.1.1.1.IsPrime := u.1.1.2.1; rw [a u]; exact pow_inertiaDeg _ _
  have c : vonMangoldt n = log p := by
    have : u₀.1.1.1.IsPrime := u₀.1.1.2.1
    rw [← u₀.2, pN, vonMangoldt_apply_pow (by omega), ← o u₀, vonMangoldt_apply_pow (u₀.1.1.1.inertiaDeg_pos ℤ).ne', vonMangoldt_apply_prime a']
  let W (q : B) : ℝ := ((q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ : ℕ) : ℝ) * log p
  have v : 0 ≤ log p := log_nonneg (by exact_mod_cast a'.one_le)
  have z : ∑' q, W q = finrank ℚ K * log p := by
    rw [tsum_fintype]; simp only [W, ← sum_mul, ← cast_sum]; dsimp only [B]; simp only [sum_ramification_inertia_eq_finrank, RingOfIntegers.rank]
  rw [c, ← z]
  refine Summable.tsum_le_tsum_of_inj (ι := T) inc b (fun _ _ ↦ mul_nonneg (cast_nonneg _) v) (fun u ↦ ?_) Summable.of_finite Summable.of_finite
  change log (absNorm u.1.1.1) ≤ ((u.1.1.1.ramificationIdx ℤ * u.1.1.1.inertiaDeg ℤ : ℕ) : ℝ) * log p
  have : u.1.1.1.IsPrime := u.1.1.2.1; rw [← o u, cast_pow, log_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_mul_of_pos_left _ (u.1.1.1.ramificationIdx_pos ℤ)) v

theorem nL {s : ℂ} (hs : 1 < s.re) :
    -logDeriv (dedekindZeta K) s = LSeries (fun n ↦ (iM K n : ℂ)) s := by
  let f (n : ℕ) : ℂ := ((iM K n / log n : ℝ) : ℂ)
  have o (n : ℕ) : ‖f n‖ ≤ finrank ℚ K := by
    rw [norm_real, norm_eq_abs]; by_cases hn : n < 2
    · have : log (n : ℝ) = 0 := by interval_cases n <;> simp
      simp [this]
    · have b : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
      rw [abs_of_nonneg (div_nonneg (iN K n) b.le), div_le_iff₀ b]
      exact (iL K n).trans (mul_le_mul_of_nonneg_left vonMangoldt_le_log (cast_nonneg _))
  have q : LSeries.abscissaOfAbsConv f ≤ 1 := LSeries.abscissaOfAbsConv_le_of_le_const ⟨finrank ℚ K, fun n _ ↦ o n⟩
  have v : logMul f = fun n ↦ (iM K n : ℂ) := by
    ext n; simp only [logMul, f]; by_cases hn : n < 2
    · rw [i0 K hn]; simp
    · rw [← ofReal_natCast, ← ofReal_log (cast_nonneg _), ← ofReal_mul, mul_div_cancel₀ _ (log_pos (by exact_mod_cast (by omega : 1 < n))).ne']
  have l (z : ℂ) (hz : 1 < z.re) : dedekindZeta K z = exp (LSeries f z) := by
    rw [zE K hz]; congr 1
    let N (P : PI K) := absNorm P.1
    let w (u : PI K × ℕ) : ℂ := (N u.1 : ℂ) ^ (-((u.2 + 1 : ℕ) : ℂ) * z) / ((u.2 + 1 : ℕ) : ℂ)
    have j (P : PI K) : 0 < N P := lt_of_lt_of_le two_pos (n2 P)
    have h3 : Summable (fun P : PI K ↦ (N P : ℝ) ^ (-z.re)) :=
      ((hN K hz).summable.norm.comp_injective (i := fun P : PI K ↦ (⟨P.1, P.2.2⟩ : NZ K))
        fun _ _ h ↦ ext (congrArg (fun J : NZ K ↦ J.1) h)).congr fun P ↦ by
        change ‖(N P : ℂ) ^ (-z)‖ = _; rw [norm_natCast_cpow_of_pos (j P), neg_re]
    have e (P : PI K) (k : ℕ) : ‖w (P, k)‖ ≤ (N P : ℝ) ^ (-z.re) * (1 / 2 : ℝ) ^ k := by
      have g : (2 : ℝ) ≤ N P := by exact_mod_cast n2 P
      have hr : (N P : ℝ) ^ (-z.re) ≤ 1 / 2 :=
        (Real.rpow_le_rpow_of_nonpos zero_lt_two g (by linarith)).trans
          ((Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith) : (2 : ℝ) ^ (-z.re) ≤ (2 : ℝ) ^ (-(1 : ℝ))).trans_eq (by rw [Real.rpow_neg_one]; norm_num))
      dsimp only [w]
      rw [norm_div, norm_natCast_cpow_of_pos (j P), norm_natCast,
        show (-((k + 1 : ℕ) : ℂ) * z).re = -((k + 1 : ℕ) : ℝ) * z.re by rw [neg_mul, neg_re, ← ofReal_natCast, re_ofReal_mul]; ring]
      calc (N P : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * z.re) / ((k + 1 : ℕ) : ℝ)
          ≤ (N P : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * z.re) := div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos k)
        _ = (N P : ℝ) ^ (-z.re) * ((N P : ℝ) ^ (-z.re)) ^ k := by
            rw [← pow_succ', ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; ring
        _ ≤ _ := by gcongr
    have d (P : PI K) : Summable (fun k ↦ ‖w (P, k)‖) := (summable_geometric_two.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) (e P)
    have a : Summable w := Summable.of_norm ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨d,
      (h3.mul_left 2).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun P ↦
        (Summable.tsum_le_tsum (e P) (d P) (summable_geometric_two.mul_left _)).trans_eq (by rw [tsum_mul_left, tsum_geometric_two, mul_comm])⟩)
    have y (P : PI K) : -Complex.log (1 - (N P : ℂ) ^ (-z)) = ∑' k : ℕ, w (P, k) := by
      rw [← (hasSum_taylorSeries_neg_log' (cL hz P)).tsum_eq]
      refine tsum_congr fun k ↦ ?_; dsimp only [w]; congr 1
      · rw [← cpow_nat_mul]; congr 1; push_cast; ring
      · push_cast; rfl
    rw [tsum_congr y, ← a.tsum_prod' (fun P ↦ a.prod_factor P), ← (a.hasSum.tsum_fiberwise (pN K)).tsum_eq]
    refine tsum_congr fun n ↦ ?_; by_cases hn : n < 2
    · have : IsEmpty ↑(pN K ⁻¹' {n}) := ⟨fun u ↦ by have := pG u.1; have g : pN K u.1 = n := u.2; omega⟩
      rw [tsum_empty]; interval_cases n
      · simp [term]
      · simp [term, f, i0 K (by omega)]
    · have m (u : ↑(pN K ⁻¹' {n})) : w u.1 = ((log (N u.1.1) / log n : ℝ) : ℂ) * (n : ℂ) ^ (-z) := by
        have c : N u.1.1 ^ (u.1.2 + 1) = n := u.2
        have t : log (n : ℝ) = (u.1.2 + 1 : ℝ) * log (N u.1.1) := by
          rw [← show (N u.1.1 : ℝ) ^ (u.1.2 + 1) = n by exact_mod_cast c, log_pow]; push_cast; rfl
        have p : log (N u.1.1 : ℝ) ≠ 0 := (log_pos (by exact_mod_cast (n2 u.1.1).trans_lt' one_lt_two)).ne'
        rw [show ((log (N u.1.1) / log n : ℝ) : ℂ) = 1 / ((u.1.2 + 1 : ℕ) : ℂ) by
          rw [t, mul_comm, div_mul_eq_div_div, div_self p]; push_cast; rfl, one_div, inv_mul_eq_div]
        dsimp only [w]; congr 1
        rw [show (n : ℂ) = ((N u.1.1 ^ (u.1.2 + 1) : ℕ) : ℂ) from congrArg Nat.cast c.symm, cast_pow, ← natCast_cpow_natCast_mul]; congr 1; ring
      rw [tsum_congr m, tsum_mul_right]; simp only [term, cpow_neg, div_eq_mul_inv, if_neg (by omega : n ≠ 0)]; congr 1
      simp only [f, iM, div_eq_mul_inv, ofReal_mul, ofReal_inv, ← ofReal_tsum, tsum_mul_right]; rfl
  have r : HasDerivAt (LSeries f) (-LSeries (fun n ↦ (iM K n : ℂ)) s) s := by rw [← v]; exact LSeries_hasDerivAt (q.trans_lt (by exact_mod_cast hs))
  have hζ := r.cexp.congr_of_eventuallyEq (by filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz using l z hz)
  rw [logDeriv_apply, hζ.deriv, l s hs, mul_div_cancel_left₀ _ (exp_ne_zero _), neg_neg]

theorem dE :
    ∃ (W : Set ℂ) (F : ℂ → ℂ), IsOpen W ∧ {s : ℂ | 1 ≤ s.re} ⊆ W ∧ DifferentiableOn ℂ F W ∧
      ∀ s : ℂ, 1 < s.re → F s = -logDeriv (dedekindZeta K) s - 1 / (s - 1) := by
  let r : ℝ := 1 - (finrank ℚ K : ℝ)⁻¹
  have d : r < 1 := sub_lt_self _ (inv_pos.mpr (cast_pos.mpr Module.finrank_pos))
  obtain ⟨G, hG, hagree⟩ := W.dR K
  let κ : ℂ := dedekindZeta_residue K; let Z (s : ℂ) := G s + κ / (s - 1); let V (s : ℂ) := κ + (s - 1) * G s
  have o (s : ℂ) (hs : r < s.re) : AnalyticAt ℂ V s := analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul (hG s hs))
  have c (s : ℂ) (hs : 1 < s.re) : Z s = dedekindZeta K s := by simp only [Z, κ, hagree s hs, sub_add_cancel]
  have q (s : ℂ) (hs : s ≠ 1) : V s = (s - 1) * Z s := by dsimp [V, Z]; field_simp [sub_ne_zero.mpr hs]; ring
  have l (s : ℂ) (hs : r < s.re) (hs' : s ≠ 1) : DifferentiableAt ℂ Z s :=
    (hG s hs).differentiableAt.add ((differentiableAt_const κ).div (differentiableAt_id.sub_const _) (sub_ne_zero.mpr hs'))
  have h1 : (fun x : ℝ ↦ Z (1 + x)) =O[𝓝[>] 0] fun x ↦ (1 : ℂ) / x := by
    have k : Tendsto (fun x : ℝ ↦ V (1 + x)) (𝓝[>] 0) (𝓝 (V 1)) :=
      (o 1 d).continuousAt.tendsto.comp ((by simpa [Pi.add_def] using ((continuous_const.add continuous_ofReal).tendsto (0 : ℝ)) :
        Tendsto (fun x : ℝ ↦ (1 : ℂ) + x) (𝓝 0) (𝓝 1)).mono_left nhdsWithin_le_nhds)
    have h2 : ∀ᶠ x : ℝ in 𝓝[>] 0, (x : ℂ) ≠ 0 := eventually_nhdsWithin_of_forall fun x hx ↦ ofReal_ne_zero.mpr (mem_Ioi.mp hx).ne'
    refine (isBigO_mul_iff_isBigO_div h2).mp ((k.isBigO_one ℂ).congr' ?_ EventuallyEq.rfl)
    filter_upwards [h2] with x hx; rw [q _ (by simpa using hx)]; simp
  have h3 (σ t : ℝ) (hσ : 1 < σ) : 1 ≤ ‖dedekindZeta K σ ^ 3 * dedekindZeta K (σ + I * t) ^ 4 * dedekindZeta K (σ + 2 * I * t)‖ := by
    let n (P : PI K) := absNorm P.1; let a (P : PI K) := (n P : ℝ) ^ (-σ); let z (P : PI K) := (n P : ℂ) ^ (-(I * t))
    have b (P : PI K) : n P ≠ 0 := fun h ↦ P.2.2 (absNorm_eq_zero_iff.mp h)
    have h4 (P : PI K) : 0 ≤ a P := Real.rpow_nonneg (cast_nonneg _) _
    have j (P : PI K) : (a P : ℂ) = (n P : ℂ) ^ (-(σ : ℂ)) := by simp only [a, ofReal_cpow (cast_nonneg _), ofReal_neg, ofReal_natCast]
    have p (P : PI K) : (a P : ℂ) * z P = (n P : ℂ) ^ (-(σ + I * t)) := by rw [j, neg_add, cpow_add _ _ (cast_ne_zero.mpr (b P))]
    have m (P : PI K) : (a P : ℂ) * z P ^ 2 = (n P : ℂ) ^ (-(σ + 2 * I * t)) := by
      rw [j, neg_add, cpow_add _ _ (cast_ne_zero.mpr (b P)), show -(2 * I * t) = (2 : ℕ) * -(I * t) by ring, cpow_nat_mul]
    have h5 : 1 < ((σ : ℂ) + I * t).re := by simpa using hσ
    have y : 1 < ((σ : ℂ) + 2 * I * t).re := by simpa [mul_re] using hσ
    rw [zE K (by simpa using hσ), zE K h5, zE K y]
    have hh := W.e1 a z h4 (fun P ↦ by rw [← Complex.norm_of_nonneg (h4 P), j]; exact cL (by simpa using hσ) P)
      (fun P ↦ by change ‖(n P : ℂ) ^ (-(I * t))‖ = 1; rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (b P))]; simp)
      (by simpa only [j, n] using sL K (s := (σ : ℂ)) (by simpa using hσ))
      (by simpa only [p, n] using sL K h5) (by simpa only [m, n] using sL K y)
    simp only [p, m] at hh; simpa only [j, n] using hh
  have h7 (s : ℂ) (hs : 1 ≤ s.re) : V s ≠ 0 := by
    by_cases e : s = 1
    · subst s; simpa [V, κ] using dedekindZeta_residue_ne_zero K
    rw [q s e]; refine mul_ne_zero (sub_ne_zero.mpr e) ?_
    rcases hs.eq_or_lt with hb | hh
    · have es : s = 1 + I * s.im := by conv_lhs => rw [← re_add_im s, ← hb, ofReal_one, mul_comm]
      have k : s.im ≠ 0 := fun h ↦ e (by simpa [h] using es)
      rw [es]; refine W.bN Z s.im h1 (l _ (by simp [d]) (by simp [k])) (l _ (by simpa [mul_re] using d) (by simp [k])).continuousAt fun x hx ↦ ?_
      have hh := h3 (1 + x) s.im (by linarith); push_cast at hh
      simpa only [c _ (by simp [hx] : 1 < (1 + (x : ℂ)).re), c _ (by simpa using hx : 1 < (1 + (x : ℂ) + I * s.im).re),
        c _ (by simpa [mul_re] using hx : 1 < (1 + (x : ℂ) + 2 * I * s.im).re)] using hh
    · rw [c s hh, zE K hh]; exact exp_ne_zero _
  refine ⟨{s | r < s.re ∧ V s ≠ 0}, fun s ↦ -logDeriv V s,
    isOpen_iff_mem_nhds.mpr fun s ⟨hsr, hsv⟩ ↦ inter_mem ((isOpen_lt continuous_const continuous_re).mem_nhds hsr) ((o s hsr).continuousAt.eventually_ne hsv),
    fun s hs ↦ ⟨d.trans_le hs, h7 s hs⟩,
    fun s ⟨hsr, hsv⟩ ↦ (((o s hsr).deriv.differentiableAt.div (o s hsr).differentiableAt hsv).neg).differentiableWithinAt, fun s hs ↦ ?_⟩
  have b : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hnh := (isOpen_lt continuous_const continuous_re).mem_nhds hs
  have u : V =ᶠ[𝓝 s] (fun w ↦ (w - 1) * dedekindZeta K w) := by filter_upwards [hnh] with w hw; rw [q w (fun e ↦ by simp [e] at hw), c w hw]
  have hdiff := (l s (d.trans hs) b).congr_of_eventuallyEq (by filter_upwards [hnh] with w hw using (c w hw).symm)
  have hl : logDeriv V s = logDeriv (fun w : ℂ ↦ (w - 1) * dedekindZeta K w) s := by simp only [logDeriv_apply]; exact congrArg₂ (· / ·) u.deriv_eq u.eq_of_nhds
  change -logDeriv V s = _
  rw [hl, logDeriv_mul (f := fun w : ℂ ↦ w - 1) (g := dedekindZeta K) s (sub_ne_zero.mpr b)
      (by rw [zE K hs]; exact exp_ne_zero _) (differentiableAt_id.sub_const 1) hdiff,
    show logDeriv (fun w : ℂ ↦ w - 1) s = 1 / (s - 1) from congrArg (fun v : ℂ ↦ v / (s - 1)) ((hasDerivAt_id s).sub_const 1).deriv]; ring

theorem pCh :
    Tendsto (fun x : ℝ ↦ (∑ j ∈ range (⌊x⌋₊ + 1), iM K j) / x) atTop (𝓝 1) := by
  let ψ (x : ℝ) : ℝ := ∑ j ∈ Finset.Icc 1 ⌊x⌋₊, iM K j
  let φ (t : ℝ) : ℝ := Real.exp (-t) * ψ (Real.exp t)
  let d : ℝ := finrank ℚ K; let C : ℝ := d * (log 4 + 4)
  have o (n : ℕ) : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hψm : Monotone ψ := fun _ _ h ↦ sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono h)) fun j _ _ ↦ iN K j
  have hψn (x : ℝ) (_ : 1 ≤ x) : 0 ≤ ψ x := sum_nonneg fun j _ ↦ iN K j
  have hψl (x : ℝ) (hx : 0 ≤ x) : ψ x ≤ C * x :=
    ((sum_le_sum fun j _ ↦ iL K j).trans_eq (by rw [← mul_sum, psi_eq_sum_Icc, o, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add])).trans
      ((mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self hx) (cast_nonneg _)).trans_eq (by ring))
  have hφm : Measurable φ := (Real.continuous_exp.comp continuous_neg).measurable.mul (hψm.comp Real.exp_monotone).measurable
  have hψe (u : ℝ) : φ u ≤ C :=
    (mul_le_mul_of_nonneg_left (hψl _ (exp_pos u).le) (exp_pos _).le).trans_eq
      (by rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one])
  have hψloc : LocallyIntegrableOn (fun t : ℝ ↦ ((φ t - 1 : ℝ) : ℂ)) (Ici 0) := fun t _ ↦ by
    refine ⟨Icc 0 (t + 1), mem_nhdsWithin.mpr ⟨Ioo (t - 1) (t + 1), isOpen_Ioo, ⟨by linarith, by linarith⟩, fun u ⟨h1, h2⟩ ↦ ⟨h2, h1.2.le⟩⟩,
      Measure.integrableOn_of_bounded measure_Icc_lt_top.ne (continuous_ofReal.measurable.comp (hφm.sub measurable_const)).aestronglyMeasurable (M := C + 1) ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    rw [norm_real, norm_eq_abs, abs_le]
    have : 0 ≤ C := by have := log_nonneg (by norm_num : (1 : ℝ) ≤ 4); positivity
    constructor <;> linarith [hψe u, mul_nonneg (exp_pos (-u)).le (hψn _ (Real.one_le_exp hu.1))]
  obtain ⟨W, F, hWo, hWs, hFd, hFe⟩ := dE K
  let g (z : ℂ) : ℂ := (F (z + 1) - 1) / (z + 1)
  have q (z : ℂ) (t : ℝ) : (-z * (t : ℂ)).re = -z.re * t := by simp [mul_re]
  have v (z : ℂ) (hz : 0 < z.re) : g z = ∫ t in Ioi (0 : ℝ), ((φ t - 1 : ℝ) : ℂ) * exp (-z * t) := by
    have a : 1 < (z + 1).re := by simp [hz]
    have e : z + 1 ≠ 0 := fun h ↦ by have := congrArg re h; simp at this; linarith
    have c : z ≠ 0 := fun h ↦ by subst h; simp at hz
    have hψO : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, iM K j) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) :=
      IsBigO.of_bound C (Eventually.of_forall fun n ↦ by
        rw [Real.rpow_one, norm_eq_abs, norm_eq_abs, abs_of_nonneg (sum_nonneg fun j _ ↦ iN K j), abs_of_nonneg (cast_nonneg n)]
        simpa only [ψ, Nat.floor_natCast] using hψl n (cast_nonneg n))
    have p : g z = (∫ x in Ioi (1 : ℝ), (ψ x : ℂ) * (x : ℂ) ^ (-(z + 1 + 1))) - 1 / z := by
      rw [show g z = LSeries (fun n ↦ (iM K n : ℂ)) (z + 1) / (z + 1) - 1 / z by
            dsimp only [g]; rw [hFe (z + 1) a, nL K a, add_sub_cancel_right]; field_simp [c, e]; ring,
        LSeries_eq_mul_integral_of_nonneg (iM K) zero_le_one a hψO (iN K), mul_div_cancel_left₀ _ e]
      congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [ψ]
    have m : (∫ x in Ioi (1 : ℝ), (ψ x : ℂ) * (x : ℂ) ^ (-(z + 1 + 1))) = ∫ t in Ioi (0 : ℝ), (φ t : ℂ) * exp (-z * t) := by
      rw [show Ioi (1 : ℝ) = Real.exp '' Ioi (0 : ℝ) by
            ext x; simp only [Set.mem_image, Set.mem_Ioi]
            exact ⟨fun hx ↦ ⟨log x, log_pos hx, Real.exp_log (by linarith)⟩, fun ⟨t, ht, h⟩ ↦ h ▸ Real.one_lt_exp_iff.mpr ht⟩,
        integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [φ]
      rw [abs_of_pos (exp_pos t), real_smul, ofReal_mul, ofReal_exp, ofReal_exp, cpow_def_of_ne_zero (exp_ne_zero _),
        log_exp (by simp [pi_pos]) (by simp [pi_pos.le]),
        show (t : ℂ) * -(z + 1 + 1) = (-(t : ℂ)) + (-(t : ℂ)) + -z * t by ring, exp_add, exp_add, ofReal_neg]
      have l : exp (t : ℂ) * exp (-(t : ℂ)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      linear_combination (ψ (Real.exp t) : ℂ) * exp (-z * t) * exp (-(t : ℂ)) * l
    have b : IntegrableOn (fun t : ℝ ↦ exp (-z * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _; rw [norm_exp, q])
    have k : (1 : ℂ) / z = ∫ t in Ioi (0 : ℝ), exp (-z * t) := by
      simpa [neg_div, one_div] using (integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun t _ ↦ ((((by simpa using (ofRealCLM.hasDerivAt (x := t)).const_mul (-z) : HasDerivAt (fun u : ℝ ↦ -z * u) (-z) t).cexp).neg).div_const z).congr_deriv (by field_simp [c]))
        b (squeeze_zero_norm (fun u ↦ by rw [norm_div, Pi.neg_apply, norm_neg, norm_exp, q])
          (by simpa using ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hz))).div_const ‖z‖)))).symm
    have f : IntegrableOn (fun t : ℝ ↦ (φ t : ℂ) * exp (-z * t)) (Ioi 0) :=
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul C).mono'
        ((continuous_ofReal.measurable.comp hφm).mul (Continuous.measurable (by fun_prop))).aestronglyMeasurable
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            rw [norm_mul, norm_real, norm_eq_abs, norm_exp, q, abs_of_nonneg (mul_nonneg (exp_pos _).le (hψn _ (Real.one_le_exp ht.le)))]
            exact mul_le_mul_of_nonneg_right (hψe t) (exp_pos _).le)
    rw [p, m, k, ← integral_sub f b]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by push_cast; ring
  exact (N.pL (hψm.monotoneOn _) hψn (fun x hx ↦ hψl x (by linarith)) hψloc
    ((hWo.preimage (continuous_id.add continuous_const)).inter (isOpen_ne.preimage (continuous_id.add continuous_const)))
    (fun z hz ↦ ⟨hWs (by change 1 ≤ (z + 1).re; simp; linarith [show 0 ≤ z.re from hz]),
      fun h0 ↦ by have := congrArg re h0; simp at this; linarith [show 0 ≤ z.re from hz]⟩)
    (fun z ⟨hzW, hz0⟩ ↦ (((hFd.differentiableAt (hWo.mem_nhds hzW)).comp z (differentiableAt_id.add_const (1 : ℂ))).sub_const (1 : ℂ)).div
      (differentiableAt_id.add_const (1 : ℂ)) hz0 |>.differentiableWithinAt)
    v).congr fun x ↦ by rw [Nat.range_succ_eq_Icc_zero, o, sum_insert (by simp), i0 K (by omega), zero_add]

open scoped Classical in
lemma pD (l : Tendsto (fun x : ℝ ↦ (∑ j ∈ range (⌊x⌋₊ + 1), iM K j) / x) atTop (𝓝 1)) (S : ℕ → Prop)
    (m : ∀ᶠ n in atTop, n.Prime → iM K n = if S n then (finrank ℚ K : ℝ) * log n else 0) :
    Tendsto (fun x ↦ pC S x * (log x / x)) atTop (𝓝 (1 / (finrank ℚ K : ℝ))) := by
  let d : ℝ := finrank ℚ K; have k : d ≠ 0 := cast_ne_zero.mpr Module.finrank_pos.ne'
  have hθK : Tendsto (fun x : ℝ ↦ (∑ p ∈ primesLE ⌊x⌋₊, iM K p) / x) atTop (𝓝 1) := by
    obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
    have e : Tendsto (fun x : ℝ ↦ d * C * (√x / x)) atTop (𝓝 0) := by
      have f : (fun x : ℝ ↦ √x / x) =ᶠ[atTop] fun x ↦ x ^ (-(1 / 2 : ℝ)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [Real.sqrt_eq_rpow, show -(1 / 2 : ℝ) = 1 / 2 - 1 by ring, Real.rpow_sub hx, Real.rpow_one]
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr' f.symm).const_mul (d * C)
    have low := l.sub e; rw [sub_zero] at low
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low l ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      let n := ⌊x⌋₊
      have hsum := sum_filter_add_sum_filter_not (range (n + 1)) Nat.Prime (iM K)
      have o : ∑ j ∈ (range (n + 1)).filter (¬Nat.Prime ·), vonMangoldt j = psi x - theta x := by
        rw [psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, ← Nat.range_succ_eq_Icc_zero]
        have ht := sum_filter_add_sum_filter_not (range (n + 1)) Nat.Prime vonMangoldt
        have q : ∑ p ∈ (range (n + 1)).filter Nat.Prime, vonMangoldt p = ∑ p ∈ (range (n + 1)).filter Nat.Prime, log p :=
          sum_congr rfl fun p hp ↦ vonMangoldt_apply_prime (mem_filter.mp hp).2
        change _ = (∑ j ∈ range (n + 1), vonMangoldt j) - _; linarith only [ht, q]
      have g : ∑ j ∈ (range (n + 1)).filter (¬Nat.Prime ·), iM K j ≤ d * (C * √x) :=
        ((sum_le_sum fun j _ ↦ iL K j).trans (by rw [← mul_sum, o])).trans (mul_le_mul_of_nonneg_left (hC x) (cast_nonneg _))
      change (∑ j ∈ range (n + 1), iM K j) / x - d * C * (√x / x) ≤ (∑ p ∈ primesLE n, iM K p) / x
      rw [Nat.primesLE_eq_filter_range, le_div_iff₀ (by linarith : 0 < x)]; field_simp; linarith only [g, hsum]
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Nat.primesLE_eq_filter_range]; exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun j _ _ ↦ iN K j) hx.le
  let b (n : ℕ) : ℝ := if n.Prime then iM K n else 0; let a (n : ℕ) : ℝ := if n.Prime ∧ S n then log n else 0
  have v : Tendsto (fun n ↦ b n - d * a n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.congr' (by filter_upwards [m] with n hn; by_cases hp : n.Prime <;> [by_cases h : S n <;> simp [a, b, hp, h, hn hp, d]; simp [a, b, hp]])
  have z : Tendsto (fun x : ℝ ↦ (∑ j ∈ range (⌊x⌋₊ + 1), (b j - d * a j)) / x) atTop (𝓝 0) := by
    have hm := ((by simpa [div_eq_inv_mul] using v.cesaro : Tendsto (fun n : ℕ ↦ (∑ j ∈ range n, (b j - d * a j)) / n) atTop (𝓝 0)).comp
      ((tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop)).mul
      ((isEquivalent_iff_tendsto_one (eventually_ne_atTop (0 : ℝ))).mp ((isEquivalent_nat_floor (R := ℝ)).add_isLittleO (isLittleO_const_id_atTop 1)))
    rw [mul_one] at hm; exact hm.congr fun x ↦ by simp only [Function.comp_apply, cast_add, cast_one, Pi.div_apply, Pi.add_apply]; field_simp
  have c : Tendsto (fun x : ℝ ↦ (∑ j ∈ range (⌊x⌋₊ + 1), b j) / x) atTop (𝓝 1) := by simpa only [b, ← sum_filter, Nat.primesLE_eq_filter_range] using hθK
  have h₂ := (c.sub z).div_const d; rw [sub_zero] at h₂
  simpa only [pC, mul_div_assoc] using cT S (1 / d) (h₂.congr fun x ↦ by
    simp only [sum_sub_distrib, ← mul_sum, Nat.primesLE_eq_filter_range, filter_filter, sum_filter, a]; field_simp; ring)

lemma rD (f : ℤ[X]) (g : f.Monic) [IsSplittingField ℚ K (f.map (ιR ℚ))] :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ y : 𝓞 K, D * y ∈ adjoin ℤ {y : 𝓞 K | aeval y f = 0} := by
  classical
  let R := adjoin ℤ {y : 𝓞 K | aeval y f = 0}
  have o (x : K) : ∃ d : ℤ, d ≠ 0 ∧ ∃ y : 𝓞 K, y ∈ R ∧ (d : K) * x = y := by
    have v : x ∈ adjoin ℚ ((f.map (ιR ℚ)).rootSet K) := by rw [IsSplittingField.adjoin_rootSet K _]; exact Algebra.mem_top
    induction v using Algebra.adjoin_induction with
    | mem x hx =>
      have c : aeval x f = 0 := by simpa only [← algebraMap_int_eq, aeval_map_algebraMap] using (mem_rootSet'.mp hx).2
      let y : 𝓞 K := ⟨x, f, g, c⟩
      exact ⟨1, one_ne_zero, y, Algebra.subset_adjoin ((aeval_algebraMap_eq_zero_iff K y f).mp c), by rw [Int.cast_one, one_mul]; rfl⟩
    | algebraMap q =>
      refine ⟨q.den, by exact_mod_cast q.den_nz, q.num, R.intCast_mem q.num, ?_⟩
      simp only [Int.cast_natCast, map_intCast]; rw [← map_natCast (algebraMap ℚ K) q.den, ← map_mul, ← map_intCast (algebraMap ℚ K)]
      congr 1; have h := Rat.num_div_den q; field_simp at h; linarith
    | add _ _ _ _ hx hy =>
      obtain ⟨d, hd, a, ha, hda⟩ := hx; obtain ⟨e, c, b, hb, heb⟩ := hy
      refine ⟨d * e, mul_ne_zero hd c, e * a + d * b, add_mem (mul_mem (R.intCast_mem _) ha) (mul_mem (R.intCast_mem _) hb), ?_⟩
      change ((d * e : ℤ) : K) * _ = algebraMap (𝓞 K) K _
      simp only [Int.cast_mul, map_add, map_mul, map_intCast]; simp only [RingOfIntegers.coe_eq_algebraMap] at hda heb; rw [← hda, ← heb]; ring
    | mul _ _ _ _ hx hy =>
      obtain ⟨d, hd, a, ha, hda⟩ := hx; obtain ⟨e, c, b, hb, heb⟩ := hy
      refine ⟨d * e, mul_ne_zero hd c, a * b, mul_mem ha hb, ?_⟩
      change ((d * e : ℤ) : K) * _ = algebraMap (𝓞 K) K _
      simp only [Int.cast_mul, map_mul]; simp only [RingOfIntegers.coe_eq_algebraMap] at hda heb; rw [← hda, ← heb]; ring
  let b := RingOfIntegers.basis K; choose d hd a ha c using fun i ↦ o (b i : K)
  refine ⟨∏ i, d i, prod_ne_zero_iff.mpr (fun i _ ↦ hd i), fun y ↦ ?_⟩
  rw [← b.sum_repr y, mul_sum]; exact sum_mem fun i _ ↦ by
    rw [Algebra.smul_def, mul_left_comm]; refine mul_mem (R.algebraMap_mem _) ?_
    obtain ⟨e, c'⟩ := dvd_prod_of_mem d (mem_univ i)
    rw [c', Int.cast_mul, mul_right_comm, show (d i : 𝓞 K) * b i = a i from RingOfIntegers.ext (by simpa using c i)]
    exact mul_mem (ha i) (R.intCast_mem _)

lemma sN (f : ℤ[X]) (e : f.Monic) [IsSplittingField ℚ K (f.map (ιR ℚ))]
    (p : ℕ) [hp : Fact p.Prime] (P : (span {(p : ℤ)}).primesOver (𝓞 K)) (D : ℤ) (g : (D : ZMod p) ≠ 0)
    (h : ∀ y : 𝓞 K, D * y ∈ adjoin ℤ {y : 𝓞 K | aeval y f = 0}) :
    (f.map (ιR (ZMod p))).Splits ↔ P.1.absNorm = p := by
  have o : (f.map (ιR (𝓞 K))).Splits :=
    Splits.of_splits_map_of_injective (i := algebraMap (𝓞 K) K) (FaithfulSMul.algebraMap_injective (𝓞 K) K)
      (by rw [mIm, ← mIm f (algebraMap ℚ K)]; exact IsSplittingField.splits K _) (by
        rw [mIm]; intro x hx; exact ⟨⟨x, f, e, by simpa only [aeval_def, algebraMap_int_eq, ← eval_map] using (isRoot_of_mem_roots hx).eq_zero⟩, rfl⟩)
  have c : P.1 ≠ ⊥ := absNorm_eq_zero_iff.not.mp ((pow_inertiaDeg p P.1) ▸ pow_ne_zero _ hp.out.ne_zero)
  have : P.1.IsMaximal := P.2.1.isMaximal c
  let F := (𝓞 K) ⧸ P.1; let : Field F := Ideal.Quotient.field P.1
  have : CharP F p := ringChar.of_eq (by rw [ringChar_quot, ← P.2.2.over]; simp)
  let i : ZMod p →+* F := ZMod.castHom (by simp) F; let φ : 𝓞 K →+* F := Ideal.Quotient.mk P.1
  have q : (f.map (ιR (ZMod p))).Splits ↔ Function.Surjective i := ⟨fun hs w ↦ by
    have d (y : 𝓞 K) (a : y ∈ adjoin ℤ {y : 𝓞 K | aeval y f = 0}) : φ y ∈ i.range := by
      induction a using Algebra.adjoin_induction with
      | mem y a =>
        change aeval y f = 0 at a
        have a' : (f.map (ιR (𝓞 K))).IsRoot y := by simpa only [IsRoot.def, eval_map, aeval_def, algebraMap_int_eq] using a
        refine hs.mem_range_of_isRoot (e.map _).ne_zero ?_; rw [mIm]; simpa only [mIm] using a'.map (f := φ)
      | algebraMap z => exact ⟨(z : ZMod p), by simp⟩
      | add _ _ _ _ hx a => rw [map_add]; exact i.range.add_mem hx a
      | mul _ _ _ _ hx a => rw [map_mul]; exact i.range.mul_mem hx a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w; obtain ⟨v, hv⟩ := d _ (h y)
    exact ⟨v / (D : ZMod p), by rw [map_div₀, map_intCast, show i v = (D : F) * φ y by simpa using hv,
      mul_div_cancel_left₀ _ (by simpa using (_root_.map_ne_zero i).mpr g)]⟩,
    fun hs ↦ Splits.of_splits_map_of_injective i.injective (by rw [mIm, ← mIm f φ]; exact o.map φ) (fun x _ ↦ hs x)⟩
  rw [q]; have b : Nat.card F = P.1.absNorm := rfl
  have : Finite F := Nat.finite_of_card_ne_zero (b ▸ (absNorm_eq_zero_iff.not.mpr c))
  let : Fintype F := Fintype.ofFinite F; rw [← b, Nat.card_eq_fintype_card]
  exact ⟨fun hi ↦ by simpa only [ZMod.card] using (Fintype.card_of_bijective (f := i) ⟨i.injective, hi⟩).symm,
    fun heq ↦ ((Fintype.bijective_iff_injective_and_card i).mpr ⟨i.injective, (ZMod.card p).trans heq.symm⟩).2⟩

end

theorem pS (f : ℤ[X]) (r : f.Monic) :
    Tendsto (fun x : ℝ ↦ pC (fun p ↦ (f.map (ιR (ZMod p))).Splits) x * (log x / x)) atTop
      (𝓝 (1 / (sD (f.map (ιR ℚ)) : ℝ))) := by
  classical
  let g := f.map (ιR ℚ); let K := g.SplittingField
  have : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have k {a b : Algebra ℚ K} (h : @IsSplittingField ℚ K _ _ a g) : @IsSplittingField ℚ K _ _ b g := (Subsingleton.elim a b) ▸ h
  have o : @IsSplittingField ℚ K _ _ (DivisionRing.toRatAlgebra) g := k (IsSplittingField.splittingField g)
  obtain ⟨D, hD, hc⟩ := rD K f r
  refine pD K (pCh K) _ ?_
  filter_upwards [eventually_gt_atTop (max D.natAbs (discr K).natAbs)] with p hb hp
  have : Fact p.Prime := ⟨hp⟩
  have q (z : ℤ) (hz : z ≠ 0) (h : z.natAbs < p) : ¬ (p : ℤ) ∣ z := fun hdiv ↦
    h.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) (by simpa using Int.natAbs_dvd_natAbs.mpr hdiv))
  let B := (span {(p : ℤ)}).primesOver (𝓞 K)
  have d (P : B) : (f.map (ιR (ZMod p))).Splits ↔ absNorm P.1 = p :=
    sN K f r p P D (by rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact q D hD (lt_of_le_of_lt (le_max_left ..) hb)) hc
  have j (P : B) : P.1 ≠ ⊥ := absNorm_eq_zero_iff.not.mp ((pow_inertiaDeg p P.1) ▸ pow_ne_zero _ hp.ne_zero)
  have l (P : B) : P.1.ramificationIdx ℤ = 1 := by
    have : Algebra.IsUnramifiedAt ℤ P.1 := (not_dvd_discr_iff_forall_liesOver K (𝓞 K) (Nat.prime_iff_prime_int.mp hp)).mp
      (q _ (discr_ne_zero K) (lt_of_le_of_lt (le_max_right ..) hb)) P.1 (P.2.1.isMaximal (j P)) P.2.2
    exact ramificationIdx_eq_one _ _
  let T := {u : PI K × ℕ // pN K u = p}
  have hN (u : T) : absNorm u.1.1.1 = p ∧ u.1.2 + 1 = 1 := hp.pow_eq_iff.mp u.2
  let c (u : T) : B := ⟨u.1.1.1, u.1.1.2.1, by
    have h := pM u.1; rw [u.2, hp.minFac_eq] at h
    exact (congrArg (fun m : ℕ ↦ u.1.1.1.LiesOver (span {(m : ℤ)})) h).mpr (Int.liesOver_span_absNorm u.1.1.1)⟩
  by_cases hs : (f.map (ιR (ZMod p))).Splits
  · let e : T ≃ B := ⟨c, fun P ↦ ⟨(⟨P.1, P.2.1, j P⟩, 0), by change absNorm P.1 ^ (0 + 1) = p; simpa using (d P).mp hs⟩,
      fun u ↦ ext (Prod.ext rfl (Nat.add_right_cancel ((hN u).2 : u.1.2 + 1 = 0 + 1)).symm), fun _ ↦ rfl⟩
    have v : Nat.card B = finrank ℚ K := by
      let : Fintype B := inferInstanceAs (Fintype ((span {(p : ℤ)}).primesOver (𝓞 K)))
      have n (P : B) : P.1.inertiaDeg ℤ = 1 := (hp.pow_eq_iff.mp ((pow_inertiaDeg p P.1).trans ((d P).mp hs))).2
      simpa only [l, n, mul_one, sum_const, card_univ, smul_eq_mul, RingOfIntegers.rank, Nat.card_eq_fintype_card] using
        sum_ramification_inertia_eq_finrank (span {(p : ℤ)}) (𝓞 K)
    rw [if_pos hs, iM]; change (∑' u : T, log (absNorm u.1.1.1)) = _
    simp only [(hN _).1, tsum_const, nsmul_eq_mul, Nat.card_congr e, v]
  · have : IsEmpty T := ⟨fun u ↦ hs ((d (c u)).mpr (hN u).1)⟩
    rw [if_neg hs]; exact tsum_empty (f := fun u : T ↦ log (absNorm u.1.1.1))

end Z

end

noncomputable section

namespace K

open Polynomial IntermediateField Filter Finset ZMod
open Module (finrank)
open Real (log log_pos norm_eq_abs)
open Set (mem_ofPred_eq partialDensity ncard_coe_finset)
open IsPrimitiveRoot (iff_orderOf coe_units_iff)
open IsCyclotomicExtension (algEquiv zeta zeta_spec isAbelianGalois)
open Nat (Primes prime_two primesBelow le_of_dvd mem_primeFactors prime_of_mem_primeFactors dvd_of_mem_primeFactors prod_primeFactors_of_squarefree cast_pos cast_le cast_prod)
open scoped Topology Classical
open Z (sD pC pS ιR)

abbrev KF (a : ℤ) (k : ℕ) := (X ^ k - C (a : ℚ)).SplittingField
def kD (a : ℤ) (k : ℕ) : ℕ := finrank ℚ (KF a k)
def kM (a : ℤ) (k : ℕ) : ℕ :=
  ∏ q ∈ k.primeFactors.filter (fun q ↦ if q = 2 then ∃ β : CyclotomicField k ℚ, β ^ 2 = a else ∃ c : ℤ, c ^ q = a), q

instance (a : ℤ) (k : ℕ) : IsSplittingField ℚ (KF a k) (X ^ k - C (a : ℚ)) := IsSplittingField.splittingField _

lemma aP {E : Type*} [Field E] [Algebra ℚ E] [IsAbelianGalois ℚ E]
    {a : ℤ} {q : ℕ} (g : q.Prime) (h : q ≠ 2) {β : E} (hβ : β ^ q = a) : ∃ c : ℤ, c ^ q = a := by
  by_contra hno; push Not at hno
  have o : a ≠ 0 := by rintro rfl; exact hno 0 (zero_pow g.ne_zero)
  have v (b : ℚ) (hb : b ^ q = a) : False :=
    hno b.num (by exact_mod_cast (Rat.coe_int_num_of_den_eq_one ((Nat.pow_eq_one.1 (by simpa [Rat.den_pow] using congrArg Rat.den hb)).resolve_right g.ne_zero)).symm ▸ hb)
  have hirr := X_pow_sub_C_irreducible_of_prime g v
  have z : (X ^ q - C (a : ℚ)).Monic := monic_X_pow_sub_C _ g.ne_zero
  have hβ' : aeval β (X ^ q - C (a : ℚ)) = 0 := by simp [hβ]
  have f : IsIntegral ℚ β := ⟨_, z, by rwa [← aeval_def]⟩
  have e : finrank ℚ ℚ⟮β⟯ = q := by rw [adjoin.finrank f, (minpoly.eq_of_irreducible_of_monic hirr hβ' z).symm, natDegree_X_pow_sub_C]
  let x : ℚ⟮β⟯ := ⟨β, mem_adjoin_simple_self ℚ β⟩
  have hsplit := (IsAbelianGalois.tower_bot ℚ ℚ⟮β⟯ E).toIsGalois.to_normal.splits x
  rw [(minpoly.eq_of_irreducible_of_monic hirr (Subtype.ext (by simp [x, hβ])) z).symm] at hsplit
  have hcard := (card_rootSet_eq_natDegree (separable_X_pow_sub_C _ (by exact_mod_cast g.ne_zero) (by exact_mod_cast o)) hsplit).trans natDegree_X_pow_sub_C
  obtain ⟨⟨r₁, h₁⟩, ⟨r₂, h₂⟩, hne⟩ := Fintype.one_lt_card_iff.1 (hcard ▸ g.one_lt)
  rw [mem_rootSet_of_ne z.ne_zero] at h₁ h₂; simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at h₁ h₂
  have d : r₂ ≠ 0 := by rintro rfl; rw [zero_pow g.ne_zero] at h₂; exact o (by simpa using h₂.symm)
  have hξ : IsPrimitiveRoot (r₁ / r₂) q := isPrimitiveRoot_of_mem_nthRootsFinset g
    (by rw [mem_nthRootsFinset g.pos, div_pow, h₁, h₂, div_self (h₂ ▸ pow_ne_zero _ d)])
    (fun h1 ↦ hne (Subtype.ext ((div_eq_one_iff_eq d).1 h1)))
  have hdvd := minpoly.degree_dvd ((hξ.isIntegral g.pos).tower_top (A := ℚ))
  rw [← cyclotomic_eq_minpoly_rat hξ g.pos, natDegree_cyclotomic, Nat.totient_prime g] at hdvd
  replace hdvd : q - 1 ∣ q := by convert hdvd using 1; rw [← e]; congr 1; exact Subsingleton.elim _ _
  have := Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_refl _)).1 (by rwa [Nat.sub_add_cancel g.one_lt.le])); omega

theorem dM {a : ℤ} {k : ℕ} (ha : a ≠ 0) (hk : Squarefree k) : kD a k * kM a k = k * k.totient := by
  have o : k ≠ 0 := hk.ne_zero; have : NeZero k := ⟨o⟩
  let P : ℚ[X] := X ^ k - C (a : ℚ); let L := KF a k
  have v : P ≠ 0 := X_pow_sub_C_ne_zero (pos_of_ne_zero o) _
  have z {x : L} : x ∈ P.rootSet L ↔ x ^ k = a := by rw [mem_rootSet_of_ne v]; simp [P, sub_eq_zero]
  have h1 : Fintype.card (P.rootSet L) = k := by
    rw [card_rootSet_eq_natDegree (separable_X_pow_sub_C _ (by exact_mod_cast o) (by exact_mod_cast ha)) (IsSplittingField.splits L _), natDegree_X_pow_sub_C]
  obtain ⟨⟨α, hαr⟩⟩ : Nonempty (P.rootSet L) := by rw [← Fintype.card_pos_iff, h1]; exact pos_of_ne_zero o
  have hα : α ^ k = a := z.1 hαr
  have hα0 : α ≠ 0 := by rintro rfl; rw [zero_pow o] at hα; exact ha (by exact_mod_cast hα.symm)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : L, IsPrimitiveRoot ζ k := by
    let f : P.rootSet L → rootsOfUnity k L := fun r ↦
      ⟨Units.mk0 (r.1 / α) (div_ne_zero (fun h0 ↦ ha (by have := z.1 r.2; rw [h0, zero_pow o] at this; exact_mod_cast this.symm)) hα0),
       by rw [mem_rootsOfUnity']; simp [div_pow, z.1 r.2, hα, ha]⟩
    have hf : Function.Injective f := fun r s hrs ↦ Subtype.ext ((div_left_inj' hα0).1
      (by simpa [f] using congrArg (fun u : rootsOfUnity k L ↦ ((u : Lˣ) : L)) hrs))
    exact (HasEnoughRootsOfUnity.of_card_le (by have := Nat.card_le_card_of_injective f hf; rwa [Nat.card_eq_fintype_card, h1] at this)).prim
  let F := ℚ⟮ζ⟯
  have h3 {x y : L} (hy : y ≠ 0) (h : x ^ k = y ^ k) : x / y ∈ F := by
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := x / y) (by rw [div_pow, h, div_self (pow_ne_zero _ hy)])
    rw [← hi]; exact pow_mem (mem_adjoin_simple_self ℚ ζ) _
  have h4 : F⟮α⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := ℚ), eq_top_iff,
      ← ((isSplittingField_iff_intermediateField (K := ℚ) (L := L) (p := P)).1 inferInstance).2, adjoin_le_iff]
    intro r hr; rw [← div_mul_cancel₀ r hα0]
    exact mul_mem (IntermediateField.algebraMap_mem (F⟮α⟯) (⟨r / α, h3 hα0 (by rw [z.1 hr, hα])⟩ : F)) (mem_adjoin_simple_self _ α)
  have h5 : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have h6 : IsCyclotomicExtension {k} ℚ F := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  set d := (minpoly F α).natDegree; have h7 : 0 < d := minpoly.natDegree_pos h5
  have h8 : kD a k = k.totient * d := by
    unfold kD; rw [← Module.finrank_mul_finrank ℚ F L,
      IsCyclotomicExtension.finrank F (cyclotomic.irreducible_rat (pos_of_ne_zero o)), ← finrank_top', ← h4, adjoin.finrank h5]
  have h9 {e : ℕ} (he : 0 < e) (h : α ^ e ∈ F) : d ≤ e := by
    have := minpoly.degree_le_of_ne_zero F α (X_pow_sub_C_ne_zero he (⟨α ^ e, h⟩ : F)) (by simp)
    rw [degree_X_pow_sub_C he, degree_eq_natDegree (minpoly.ne_zero h5)] at this; exact_mod_cast this
  have n : α ^ d ∈ F := by
    set f := minpoly F α; let fL := f.map (algebraMap F L)
    have hd : fL.Monic := (minpoly.monic h5).map _
    have l : f ∣ P.map (algebraMap ℚ F) := minpoly.dvd F α (by simp [P, hα])
    have hn : fL.Splits :=
      (by rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]; exact SplittingField.splits _ :
        (P.map (algebraMap ℚ F)).map (algebraMap F L) |>.Splits).of_dvd (Polynomial.map_ne_zero (Polynomial.map_ne_zero v)) (Polynomial.map_dvd _ l)
    set R := fL.roots.prod with hR
    have z' : ∀ r ∈ fL.roots, r ^ k = a := fun r hr ↦ by
      obtain ⟨g, hg⟩ := l
      have h2 := root_mul_right_of_isRoot (g.map (algebraMap F L)) ((mem_roots hd.ne_zero).1 hr)
      rw [← Polynomial.map_mul, ← hg] at h2; simpa [P, sub_eq_zero] using h2
    have ho : R ^ k = (α ^ d) ^ k := by
      have hc' : Multiset.card fL.roots = d := by rw [← hn.natDegree_eq_card_roots, natDegree_map]
      rw [show R ^ k = (fL.roots.map (· ^ k)).prod by rw [Multiset.prod_map_pow, Multiset.map_id'],
        Multiset.map_congr rfl z', Multiset.map_const', Multiset.prod_replicate, hc', ← pow_mul, mul_comm, pow_mul, hα]
    have hs : R ∈ F := by
      have h0 := hn.coeff_zero_eq_prod_roots_of_monic hd; rw [← hR, natDegree_map, coeff_map] at h0
      rw [show R = algebraMap F L ((-1) ^ d * f.coeff 0) by
        rw [map_mul, h0, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]]
      exact ((-1) ^ d * f.coeff 0 : F).2
    have hu : R ≠ 0 := fun h0 ↦ pow_ne_zero _ (pow_ne_zero _ hα0) (by rw [h0, zero_pow o] at ho; exact ho.symm)
    rw [show α ^ d = R / (R / α ^ d) by rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hu]]
    exact div_mem hs (h3 (pow_ne_zero _ hα0) ho)
  have hv {i j : ℕ} (hi : α ^ i ∈ F) (hj : α ^ j ∈ F) : α ^ Nat.gcd i j ∈ F := by
    rw [← zpow_natCast, show α ^ (Nat.gcd i j : ℤ) = (α ^ i) ^ Nat.gcdA i j * (α ^ j) ^ Nat.gcdB i j by
      rw [Nat.gcd_eq_gcd_ab, zpow_add₀ hα0, zpow_mul, zpow_mul]; simp]
    exact mul_mem (zpow_mem hi _) (zpow_mem hj _)
  have l (i : ℕ) (h : α ^ i ∈ F) : d ∣ i := by
    rw [← le_antisymm (Nat.gcd_le_left i h7) (h9 (Nat.gcd_pos_of_pos_left _ h7) (hv n h))]; exact Nat.gcd_dvd_right _ _
  obtain ⟨m, hm⟩ : d ∣ k := l k (by rw [hα]; exact intCast_mem _ a)
  have hw : m ≠ 0 := by rintro rfl; simp at hm; exact o hm
  have hx : (∃ β ∈ F, β ^ 2 = (a : L)) ↔ ∃ β : CyclotomicField k ℚ, β ^ 2 = a := by
    let _ : Algebra ℚ (CyclotomicField k ℚ) := CyclotomicField.algebra k ℚ
    let e := algEquiv {k} ℚ F (CyclotomicField k ℚ)
    exact ⟨fun ⟨β, hβ, h⟩ ↦ ⟨e ⟨β, hβ⟩, by rw [← map_pow, show (⟨β, hβ⟩ : F) ^ 2 = a from Subtype.ext (by simp [h])]; simp⟩,
      fun ⟨γ, h⟩ ↦ ⟨(e.symm γ : L), (e.symm γ).2, by
        simpa using congrArg (fun x : F ↦ (x : L)) (show (e.symm γ) ^ 2 = (a : F) by rw [← map_pow, h]; simp)⟩⟩
  have hz (q : ℕ) (b : q ∈ k.primeFactors) : q ∣ m ↔ ∃ γ ∈ F, γ ^ q = a := by
    have b' := mem_primeFactors.1 b
    have q0 : α ^ (k / q) ∈ F ↔ ∃ γ ∈ F, γ ^ q = a :=
      ⟨fun h ↦ ⟨_, h, by rw [← pow_mul, Nat.div_mul_cancel b'.2.1, hα]⟩, fun ⟨γ, hγ, hγq⟩ ↦ by
        have hγ0 : γ ≠ 0 := by rintro rfl; rw [zero_pow b'.1.ne_zero] at hγq; exact ha (by exact_mod_cast hγq.symm)
        obtain ⟨t, ht⟩ := b'.2.1
        have e1 : (α ^ (k / q)) ^ q = γ ^ q := by rw [← pow_mul, Nat.div_mul_cancel b'.2.1, hα, hγq]
        have q1 : (α ^ (k / q)) ^ k = γ ^ k := by
          calc (α ^ (k / q)) ^ k = ((α ^ (k / q)) ^ q) ^ t := by rw [← pow_mul (α ^ (k / q)) q t, ← ht]
            _ = (γ ^ q) ^ t := by rw [e1]
            _ = γ ^ k := by rw [← pow_mul γ q t, ← ht]
        rw [← div_mul_cancel₀ (α ^ (k / q)) hγ0]; exact mul_mem (h3 hγ0 q1) hγ⟩
    rw [← q0]
    refine ⟨fun ⟨t, ht⟩ ↦ by rw [show k / q = d * t by rw [hm, ht, show d * (q * t) = q * (d * t) by ring, Nat.mul_div_cancel_left _ b'.1.pos], pow_mul]; exact pow_mem n _,
      fun h ↦ by obtain ⟨t, ht⟩ := l _ h; exact ⟨t, Nat.eq_of_mul_eq_mul_left h7 (by rw [← hm, ← Nat.mul_div_cancel' b'.2.1, ht]; ring)⟩⟩
  have q2 : Squarefree m := hk.squarefree_of_dvd ⟨d, by rw [hm, mul_comm]⟩
  have hM : kM a k = m := by
    rw [← prod_primeFactors_of_squarefree q2]; unfold kM; congr 1; ext q
    rw [mem_filter, mem_primeFactors, mem_primeFactors]; constructor
    · rintro ⟨⟨b, q3, -⟩, hP⟩; refine ⟨b, (hz q (mem_primeFactors.2 ⟨b, q3, o⟩)).2 ?_, hw⟩
      by_cases h2 : q = 2
      · subst h2; simpa using hx.2 (by simpa using hP)
      · obtain ⟨c, hc⟩ := by simpa [h2] using hP
        exact ⟨c, intCast_mem _ c, by exact_mod_cast hc⟩
    · rintro ⟨b, hqm, -⟩
      have q3 : q ∣ k := hqm.trans ⟨d, by rw [hm, mul_comm]⟩
      have n' := (hz q (mem_primeFactors.2 ⟨b, q3, o⟩)).1 hqm
      refine ⟨⟨b, q3, o⟩, ?_⟩; by_cases h2 : q = 2
      · subst h2; simpa using hx.1 n'
      · simp only [h2, ↓reduceIte]; obtain ⟨γ, hγ, hγq⟩ := n'
        have := isAbelianGalois {k} ℚ F
        exact aP (E := F) b h2 (β := ⟨γ, hγ⟩) (Subtype.ext (by simp [hγq]))
  rw [h8, hM, hm]; ring

lemma dI {L : Type*} [Field L] [CharZero L] {c m : ℤ} (a : m ≠ 0) {z : L} (b : IsIntegral ℤ z) (h : (c : L) = m * z) : m ∣ c := by
  have o : (m : L) ≠ 0 := by exact_mod_cast a
  have q : z = algebraMap ℚ L ((c : ℚ) / m) := by rw [map_div₀, map_intCast, map_intCast, h]; field_simp
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algHom_iff ((Algebra.ofId ℚ L).restrictScalars ℤ) (algebraMap ℚ L).injective).1 (q ▸ b))
  have v : (m : ℚ) ≠ 0 := by exact_mod_cast a
  exact ⟨y, by exact_mod_cast (show (c : ℚ) = m * y by rw [algebraMap_int_eq, eq_intCast] at hy; rw [hy]; field_simp)⟩

lemma m4 {n : ℕ} [NeZero n] {L : Type*} [Field L] [CharZero L]
    [IsCyclotomicExtension {n} ℚ L] {ξ : L} (hξ : IsPrimitiveRoot ξ n) (hn : Odd n)
    {a₀ : ℤ} (h₀ : Squarefree a₀) {β : L} (hβ : β ^ 2 = a₀) : a₀ % 4 = 1 ∧ a₀.natAbs ∣ n := by
  have hβi : IsIntegral ℤ β := ⟨X ^ 2 - C a₀, monic_X_pow_sub_C _ two_ne_zero, by rw [← aeval_def]; simp [hβ]⟩
  have hintξ : IsIntegral ℤ ξ := hξ.isIntegral (NeZero.pos n)
  have o : minpoly ℤ ξ = cyclotomic n ℤ := (cyclotomic_eq_minpoly hξ (NeZero.pos n)).symm
  have v {x : L} (hx : IsIntegral ℤ x) : ∃ h : ℤ[X], aeval ξ h = x := by
    have := IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton hξ
    obtain ⟨y, hy⟩ := (IsIntegralClosure.isIntegral_iff (A := Algebra.adjoin ℤ {ξ})).1 hx
    obtain ⟨h, hh⟩ : (y : L) ∈ (aeval (R := ℤ) ξ).range := by rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact y.2
    exact ⟨h, hy ▸ hh⟩
  have d {p : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n) {x y : L} (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) (hxy : x ^ 2 = p * y) :
      ∃ z : L, IsIntegral ℤ z ∧ x = p * z := by
    obtain ⟨h, rfl⟩ := v hx; obtain ⟨g, rfl⟩ := v hy
    have a : cyclotomic n ℤ ∣ h ^ 2 - C (p : ℤ) * g := by rw [← o]; exact minpoly.isIntegrallyClosed_dvd hintξ (by simp [hxy])
    have := Fact.mk hp; let iP := ιR (ZMod p)
    have a' : cyclotomic n (ZMod p) ∣ (h.map iP) ^ 2 := by
      simpa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_cyclotomic] using Polynomial.map_dvd iP a
    have m : Squarefree (cyclotomic n (ZMod p)) :=
      ((X_pow_sub_one_separable_iff.2 ((natCast_eq_zero_iff n p).not.mpr hpn)).of_dvd (cyclotomic.dvd_X_pow_sub_one n _)).squarefree
    obtain ⟨q, hq⟩ := (m.dvd_pow_iff_dvd two_ne_zero).1 a'
    obtain ⟨q', rfl⟩ := Polynomial.map_surjective iP (ringHom_surjective _) q
    have l : (h - cyclotomic n ℤ * q').map iP = 0 := by simp [hq, map_cyclotomic]
    obtain ⟨r, hr⟩ := (C_dvd_iff_dvd_coeff _ _).2 fun i ↦ (intCast_zmod_eq_zero_iff_dvd _ _).1
      (by simpa only [coeff_map, coeff_zero, eq_intCast] using congrArg (fun f ↦ f.coeff i) l)
    refine ⟨aeval ξ r, adjoin_le_integralClosure hintξ (by rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨r, rfl⟩), ?_⟩
    have k : aeval ξ (cyclotomic n ℤ) = 0 := by rw [← o]; exact minpoly.aeval ℤ ξ
    simpa only [map_sub, map_mul, k, zero_mul, sub_zero, map_natCast] using congrArg (aeval ξ) hr
  have c (p : ℕ) (hp : p.Prime) (hpa : (p : ℤ) ∣ a₀) : p ∣ n := by
    by_contra hpn; obtain ⟨e', he'⟩ := hpa
    obtain ⟨z, hz, hβz⟩ := d hp hpn hβi (y := (e' : L))
      (by simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ L e'))) (by rw [hβ, he']; push_cast; ring)
    have h2 := h₀ p (dI (mul_ne_zero (by exact_mod_cast hp.ne_zero) (by exact_mod_cast hp.ne_zero)) (hz.pow 2) (by rw [← hβ, hβz]; push_cast; ring))
    rw [Int.isUnit_iff] at h2; have := hp.two_le; omega
  have b : ¬ 2 ∣ n := fun h ↦ (Nat.not_even_iff_odd.2 hn) (even_iff_two_dvd.2 h)
  have s : ¬ (2 : ℤ) ∣ a₀ := fun h2 ↦ b (c 2 prime_two (by exact_mod_cast h2))
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht⟩ : ∃ t, a₀ = 2 * t + 1 := ⟨a₀ / 2, by omega⟩
    have j : IsIntegral ℤ (((t + 1 : ℤ) : L)) := by simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ L (t + 1)))
    obtain ⟨z, hz, h1z⟩ := d prime_two b (isIntegral_one.add hβi) (j.add hβi) (x := 1 + β) (y := ((t + 1 : ℤ) : L) + β)
      (by rw [add_sq, hβ, ht]; push_cast; ring)
    have u : (4 : ℤ) ∣ a₀ - 1 := dI (by norm_num) ((hz.pow 2).sub hz) (by
      have hβ1 : β = 2 * z - 1 := by push_cast at h1z; linear_combination h1z
      push_cast; rw [← hβ, hβ1]; ring)
    omega
  · rw [← prod_primeFactors_of_squarefree (Int.squarefree_natAbs.2 h₀)]
    exact prod_primes_dvd _ (fun p hp ↦ (prime_of_mem_primeFactors hp).prime)
      fun p hp ↦ c p (prime_of_mem_primeFactors hp) (Int.natCast_dvd.2 (dvd_of_mem_primeFactors hp))

theorem sC {a a₀ c : ℤ} (ha : ¬ IsSquare a) (h₀ : Squarefree a₀) (h0 : a = a₀ * c ^ 2) {k : ℕ} (hk : Squarefree k) :
    (∃ β : CyclotomicField k ℚ, β ^ 2 = a) ↔ a₀ % 4 = 1 ∧ a₀.natAbs ∣ k := by
  have j : c ≠ 0 := by rintro rfl; exact ha ⟨0, by simp [h0]⟩
  have : NeZero k := ⟨hk.ne_zero⟩; let _ : Algebra ℚ (CyclotomicField k ℚ) := CyclotomicField.algebra k ℚ
  set F := CyclotomicField k ℚ; have j' : (c : F) ≠ 0 := by exact_mod_cast j
  have hζ := zeta_spec k ℚ F; set ζ := zeta k ℚ F
  constructor
  · rintro ⟨β₀, hβ₀⟩; set β : F := β₀ / c
    have hβ : β ^ 2 = a₀ := by dsimp [β]; rw [div_pow, hβ₀, h0]; push_cast; exact mul_div_cancel_right₀ _ (pow_ne_zero 2 j')
    obtain ⟨n, e, hn, he, hkne⟩ : ∃ n e, Odd n ∧ (e = 1 ∨ e = 2) ∧ k = e * n := by
      by_cases b : 2 ∣ k
      · obtain ⟨n, rfl⟩ := b; exact ⟨n, 2, Nat.not_even_iff_odd.1 fun ⟨m, hm⟩ ↦ absurd (hk 2 ⟨m, by rw [hm]; ring⟩) (by decide), Or.inr rfl, rfl⟩
      · exact ⟨k, 1, Nat.not_even_iff_odd.1 fun h ↦ b (even_iff_two_dvd.1 h), Or.inl rfl, (one_mul k).symm⟩
    have o : n ≠ 0 := by rintro rfl; simp at hn
    have hη : IsPrimitiveRoot (ζ ^ e) n := hζ.pow (NeZero.pos k) hkne
    have hζm : ζ ∈ ℚ⟮ζ ^ e⟯ := by
      rcases he with rfl | rfl
      · simpa using mem_adjoin_simple_self ℚ ζ
      · have q : ζ ^ n = -1 := by
          have v : (ζ ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, ← hkne]; exact hζ.pow_eq_one
          exact (mul_eq_zero.1 (by linear_combination v : (ζ ^ n - 1) * (ζ ^ n + 1) = 0)).elim
            (fun h ↦ absurd (sub_eq_zero.1 h) (hζ.pow_ne_one_of_pos_of_lt o (by omega))) eq_neg_of_add_eq_zero_left
        have : ζ = -((ζ ^ 2) ^ ((n + 1) / 2)) := by rw [← pow_mul, Nat.mul_div_cancel' (even_iff_two_dvd.1 hn.add_one), pow_succ, q]; ring
        exact Eq.mpr (congrArg (fun x ↦ x ∈ ℚ⟮ζ ^ 2⟯) this) (neg_mem (pow_mem (mem_adjoin_simple_self ℚ (ζ ^ 2)) _))
    have hβm : β ∈ ℚ⟮ζ ^ e⟯ :=
      (Algebra.adjoin_le (Set.singleton_subset_iff.2 hζm) : Algebra.adjoin ℚ {ζ} ≤ (ℚ⟮ζ ^ e⟯).toSubalgebra)
        (IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := ℚ) hζ ▸ Algebra.mem_top)
    have : NeZero n := ⟨o⟩
    have z : IsCyclotomicExtension {n} ℚ ℚ⟮ζ ^ e⟯ := by
      change IsCyclotomicExtension {n} ℚ (IntermediateField.adjoin ℚ {ζ ^ e}).toSubalgebra
      rw [adjoin_simple_toSubalgebra_of_isAlgebraic ((hη.isIntegral (NeZero.pos n)).tower_top (A := ℚ)).isAlgebraic]
      exact hη.adjoin_isCyclotomicExtension ℚ
    have hη' : IsPrimitiveRoot (AdjoinSimple.gen ℚ (ζ ^ e)) n := IsPrimitiveRoot.coe_submonoidClass_iff.mp hη
    obtain ⟨l, b⟩ := m4 (L := ℚ⟮ζ ^ e⟯) hη' hn h₀ (β := ⟨β, hβm⟩) (Subtype.ext (by simpa using hβ))
    exact ⟨l, b.trans ⟨e, by rw [hkne, mul_comm]⟩⟩
  · rintro ⟨h4, hdvd⟩
    have f (p : ℕ) (d : p ∈ a₀.natAbs.primeFactors) : ∃ g : F, g ^ 2 = ((χ₄ (p : ZMod 4) * p : ℤ) : F) := by
      have d' := prime_of_mem_primeFactors d
      have y : p ≠ 2 := by rintro rfl; have : (2 : ℤ) ∣ a₀ := Int.natCast_dvd.2 (dvd_of_mem_primeFactors d); omega
      obtain ⟨m, hm⟩ := (dvd_of_mem_primeFactors d).trans hdvd; have := Fact.mk d'
      have r : ringChar (ZMod p) ≠ 2 := by rw [ringChar_zmod_n]; exact y
      have s : ringChar F ≠ 2 := by rw [ringChar.eq_zero]; norm_num
      let χ := (quadraticChar (ZMod p)).ringHomComp (ιR F)
      have hχ₁ : χ ≠ 1 := by
        obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' r
        exact MulChar.ne_one_iff.mpr ⟨u, by simpa only [MulChar.ringHomComp_apply, hu, eq_intCast, Int.cast_neg, Int.cast_one, χ] using Ring.neg_one_ne_one_of_char_ne_two s⟩
      have hζp : IsPrimitiveRoot (ζ ^ m) p := hζ.pow (NeZero.pos k) (by rw [hm, mul_comm])
      refine ⟨gaussSum χ (AddChar.zmodChar p ((IsPrimitiveRoot.iff_def _ p).mp hζp).1), ?_⟩
      rw [gaussSum_sq hχ₁ ((quadraticChar_isQuadratic _).comp _) (AddChar.zmodChar_primitive_of_primitive_root p hζp)]
      simp [χ, quadraticChar_neg_one r, ZMod.card]; rw [Int.cast_mul, Int.cast_natCast]
    choose! g f' using f
    refine ⟨(∏ p ∈ a₀.natAbs.primeFactors, g p) * c, ?_⟩
    rw [mul_pow, ← prod_pow, prod_congr rfl f', ← Int.cast_prod, h0]; push_cast; congr 1
    exact_mod_cast (by
      rw [prod_mul_distrib, ← map_prod, ← cast_prod, ← cast_prod, prod_primeFactors_of_squarefree (Int.squarefree_natAbs.2 h₀), χ₄_nat_eq_if_mod_four]
      have habs := Int.natAbs_eq a₀; generalize a₀.natAbs = m at habs ⊢
      rcases habs with h | h <;> (have b : m % 2 = 1 := by omega)
      · have l : m % 4 = 1 := by omega
        simp only [b, l]; norm_num; omega
      · have t : m % 4 = 3 := by omega
        simp only [b, t]; norm_num; omega : (∏ p ∈ a₀.natAbs.primeFactors, χ₄ (p : ZMod 4) * (p : ℤ)) = a₀)

def lv (Q : Finset Primes) := ∏ q ∈ Q, q.1
abbrev p2 : Primes := ⟨2, prime_two⟩
def w (m : ℕ) (q : Primes) : ℝ := if q.1 ∣ m then 1 / (q.1 - 1 : ℝ) else 1 / ((q.1 : ℝ) * (q.1 - 1 : ℝ))
lemma cp {q r : Primes} (h : q ≠ r) : q.1.Coprime r.1 := (Nat.coprime_primes q.2 r.2).2 (fun e ↦ h (Subtype.ext e))

lemma sL (Q : Finset Primes) : Squarefree (lv Q) := by
  induction Q using Finset.induction_on with
  | empty => simp [lv]
  | @insert q Q hn ih =>
    rw [lv, prod_insert hn]
    exact squarefree_mul_iff.2 ⟨Nat.coprime_iff_isRelPrime.mp (Nat.Coprime.prod_right fun r hr ↦ cp (by rintro rfl; exact hn hr)),
      (Nat.prime_iff.mp q.2).squarefree, ih⟩

lemma dP (Q : Finset Primes) : lv Q * (lv Q).totient = ∏ q ∈ Q, (q.1 * (q.1 - 1)) := by
  induction Q using Finset.induction_on with
  | empty => simp [lv]
  | @insert q Q hn ih =>
    have a : q.1.Coprime (lv Q) := Nat.Coprime.prod_right fun r hr ↦ cp (by rintro rfl; exact hn hr)
    rw [show lv (insert q Q) = q.1 * lv Q by simp [lv, hn], Nat.totient_mul a, Nat.totient_prime q.2, prod_insert hn, ← ih]; ring

lemma jn (a : ℤ) (h1 : a ≠ 0) (Q : Finset Primes) :
    {p : ℕ | (p.Prime ∧ (a : ZMod p) ≠ 0) ∧ ∀ q ∈ Q, q.1 ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q.1) = 1}.HasDensity
      (1 / (kD a (lv Q) : ℝ)) {p | p.Prime} := by
  let k := lv Q; have b : k ≠ 0 := (sL Q).ne_zero; let f : ℤ[X] := X ^ k - C a
  have hlim := pS f (monic_X_pow_sub_C _ b)
  rw [show f.map (ιR ℚ) = X ^ k - C (a : ℚ) by simp [f]] at hlim
  have o {p : ℕ} (hp : p.Prime) (d : (a : ZMod p) ≠ 0) (hpk : ¬ p ∣ k) :
      (X ^ k - C (a : ZMod p)).Splits ↔ ∀ q ∈ Q, q.1 ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q.1) = 1 := by
    have : Fact p.Prime := ⟨hp⟩; have : NeZero (k : ZMod p) := ⟨(natCast_eq_zero_iff k p).not.mpr hpk⟩
    have v {n : ℕ} (h : ∀ q ∈ Q, q.1 ∣ n) : k ∣ n := prod_dvd_of_isRelPrime (fun _ _ _ _ m ↦ Nat.coprime_iff_isRelPrime.mp (cp m)) h
    constructor
    · intro hs
      have l : (X ^ k - 1 : (ZMod p)[X]).Splits := by simpa using splits_X_pow_sub_one_of_X_pow_sub_C (RingHom.id _) k d (by simpa only [Polynomial.map_id] using hs)
      obtain ⟨z, hz⟩ := (l.of_dvd (X_pow_sub_C_ne_zero (pos_of_ne_zero b) 1) (cyclotomic.dvd_X_pow_sub_one k _)).exists_eval_eq_zero
        (degree_cyclotomic_pos k _ (pos_of_ne_zero b)).ne'
      have h0 : k ∣ p - 1 := ((isRoot_cyclotomic_iff.mp hz).isUnit_unit b).dvd_of_pow_eq_one _ (by rw [← card_units p]; exact pow_card_eq_one)
      obtain ⟨y, e⟩ := hs.exists_eval_eq_zero (by rw [degree_X_pow_sub_C (pos_of_ne_zero b)]; exact_mod_cast b)
      have e' : y ^ k = a := by simpa [sub_eq_zero] using e
      have h3 : y ≠ 0 := by rintro rfl; simp [b, d.symm] at e'
      intro q hq; have h4 : q.1 ∣ k := dvd_prod_of_mem _ hq; have hqn := h4.trans h0; obtain ⟨t, ht⟩ := h4
      exact ⟨hqn, by rw [← e', ← pow_mul, ht, Nat.mul_comm q.1 t, Nat.mul_assoc, Nat.mul_div_cancel' hqn, Nat.mul_comm, pow_mul, pow_card_sub_one_eq_one h3, one_pow]⟩
    · intro h
      obtain ⟨g, c⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (isCyclic_units_prime hp); rw [Nat.card_eq_fintype_card, card_units] at c
      have c' : IsPrimitiveRoot (g : ZMod p) (p - 1) := coe_units_iff.mpr (iff_orderOf.mpr c)
      have : NeZero (p - 1) := ⟨by have := hp.one_lt; omega⟩
      obtain ⟨j, -, hj⟩ := c'.eq_pow_of_pow_eq_one (pow_card_sub_one_eq_one d)
      obtain ⟨t, ht⟩ : k ∣ j := v fun q hq ↦ by
        obtain ⟨hqN, hpow⟩ := h q hq
        have r : p - 1 ∣ j * ((p - 1) / q.1) := c'.dvd_of_pow_eq_one _ (by rw [pow_mul, hj, hpow])
        conv_lhs at r => rw [← Nat.mul_div_cancel' hqN]
        exact Nat.dvd_of_mul_dvd_mul_right (Nat.div_pos (le_of_dvd (by have := hp.one_lt; omega) hqN) q.2.pos) r
      exact X_pow_sub_C_splits_of_isPrimitiveRoot (coe_units_iff.mpr (iff_orderOf.mpr
        (orderOf_pow_orderOf_div (orderOf_pos g).ne' (show k ∣ orderOf g by rw [c]; exact v fun q hq ↦ (h q hq).1))))
        (α := (g : ZMod p) ^ t) (by rw [← pow_mul, Nat.mul_comm, ← ht, hj])
  let B := max k a.natAbs
  let P (p : ℕ) := (a : ZMod p) ≠ 0 ∧ ∀ q ∈ Q, q.1 ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q.1) = 1
  let R (p : ℕ) := (f.map (ιR (ZMod p))).Splits
  have h5 (p) (hp : p.Prime) (hb : B < p) : P p ↔ R p := by
    have h6 : ¬ p ∣ k := fun h ↦ (lt_of_le_of_lt (le_max_left ..) hb).not_ge (le_of_dvd (pos_of_ne_zero b) h)
    have d : (a : ZMod p) ≠ 0 := by
      rw [ne_eq, intCast_zmod_eq_zero_iff_dvd]
      exact fun h ↦ (lt_of_le_of_lt (le_max_right ..) hb).not_ge (le_of_dvd (Int.natAbs_pos.mpr h1) (by simpa using Int.natAbs_dvd_natAbs.mpr h))
    simpa [P, R, f, k, d, Polynomial.map_sub, Polynomial.map_pow] using (o hp d h6).symm
  have h8 : Tendsto (fun x ↦ pC P x * (log x / x)) atTop (𝓝 (1 / (kD a k : ℝ))) := by
    have h9 : Tendsto (fun x ↦ (pC P x - pC R x) * (log x / x)) atTop (𝓝 0) :=
      squeeze_zero_norm' (a := fun x ↦ ((B + 1 : ℕ) : ℝ) * |log x / x|) (by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
        rw [norm_mul, norm_eq_abs, norm_eq_abs]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have u (A C : ℕ → Prop) (hAC : ∀ p, p.Prime → B < p → A p → C p) : pC A x ≤ pC C x + (B + 1 : ℕ) := by
          unfold pC; norm_cast
          exact (card_le_card (s := (primesBelow ⌈x⌉₊).filter A) (t := ((primesBelow ⌈x⌉₊).filter C) ∪ range (B + 1)) fun p hp ↦ by
            obtain ⟨l, h2⟩ := mem_filter.mp hp; by_cases hB : B < p
            · exact mem_union_left _ (mem_filter.mpr ⟨l, hAC p (Nat.mem_primesBelow.mp l).2 hB h2⟩)
            · exact mem_union_right _ (mem_range.mpr (by omega))).trans ((card_union_le ..).trans (by rw [card_range]))
        rw [abs_le]; exact ⟨by linarith [u R P fun p hp hb h ↦ (h5 p hp hb).2 h], by linarith [u P R fun p hp hb h ↦ (h5 p hp hb).1 h]⟩)
        (by simpa using (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero : Tendsto (fun x : ℝ ↦ log x / x) atTop (𝓝 0)).abs.const_mul ((B + 1 : ℕ) : ℝ))
    have hadd := hlim.add h9; rw [add_zero] at hadd; exact hadd.congr fun x ↦ by dsimp [R]; ring
  have : IsSplittingField ℚ ℚ (X : ℚ[X]) := ⟨by simp, Subsingleton.elim _ _⟩
  have hc : sD (X : ℚ[X]) = 1 := by rw [sD, ← (IsSplittingField.algEquiv ℚ (X : ℚ[X])).toLinearEquiv.finrank_eq, Module.finrank_self]
  have he : Tendsto (fun x : ℝ ↦ pC (fun _ ↦ True) x * (log x / x)) atTop (𝓝 1) := by
    simpa only [Polynomial.map_X, Splits.X, hc, Nat.cast_one, div_one] using pS X monic_X
  have ht := (h8.div he one_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ)); rw [div_one] at ht
  refine ht.congr' ?_; filter_upwards [eventually_gt_atTop 1] with n hn
  have m : log (n : ℝ) / n ≠ 0 := div_ne_zero (log_pos (by exact_mod_cast hn)).ne' (by positivity)
  change pC P n * _ / (pC (fun _ ↦ True) n * _) = _
  rw [mul_div_mul_right _ _ m, partialDensity,
    show (({p | (p.Prime ∧ (a : ZMod p) ≠ 0) ∧ ∀ q ∈ Q, q.1 ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q.1) = 1} ∩ {p | p.Prime}) ∩ Set.Iio n) =
        (((primesBelow n).filter P : Finset ℕ) : Set ℕ) by ext p; simp [P, Nat.mem_primesBelow, Set.mem_Iio]; tauto,
    show ({p : ℕ | p.Prime} ∩ Set.Iio n) = (primesBelow n : Set ℕ) by ext p; simp [Nat.mem_primesBelow, and_comm],
    ncard_coe_finset, ncard_coe_finset]
  simp only [pC, Nat.ceil_natCast, filter_true]; congr 2; congr 1; ext; simp

lemma mS (R : Set ℕ) (E : Primes → ℕ → Prop) (w u : Primes → ℝ) (P : Finset Primes) :
    ∀ (A : Set ℕ) (c d : ℝ),
      (∀ Q ⊆ P, {n ∈ A | ∀ q ∈ Q, E q n}.HasDensity (c * ∏ q ∈ Q, w q + d * ∏ q ∈ P, (if q ∈ Q then w q else u q)) R) →
      {n ∈ A | ∀ q ∈ P, ¬ E q n}.HasDensity (c * ∏ q ∈ P, (1 - w q) + d * ∏ q ∈ P, (u q - w q)) R := by
  have o {S T : Set ℕ} {s t : ℝ} (hTS : T ⊆ S) (hS : S.HasDensity s R) (hT : T.HasDensity t R) : (S \ T).HasDensity (s - t) R :=
    (hS.sub hT).congr' (Eventually.of_forall fun b ↦ by
      dsimp [partialDensity]; let J (U : Set ℕ) := (U ∩ R) ∩ Set.Iio b
      have hc := Set.ncard_sdiff_add_ncard_of_subset (s := J T) (t := J S) (fun _ h ↦ ⟨⟨hTS h.1.1, h.1.2⟩, h.2⟩) ((Set.finite_Iio b).subset Set.inter_subset_right)
      have a : ((J S \ J T).ncard : ℝ) = (J S).ncard - (J T).ncard := eq_sub_of_add_eq (by exact_mod_cast hc)
      change ((J S).ncard : ℝ) / _ - ((J T).ncard : ℝ) / _ = ((J (S \ T)).ncard : ℝ) / _
      rw [show J (S \ T) = J S \ J T by ext n; simp only [J, Set.mem_inter_iff, Set.mem_sdiff]; tauto, ← sub_div, a])
  induction P using Finset.induction_on with
  | empty => intro A c d h; simpa using h ∅ (empty_subset _)
  | @insert q P hq ih =>
    intro A c d h
    have hA := ih A c (d * u q) fun Q hQP ↦ by simpa only [prod_insert hq, if_neg (fun hx ↦ hq (hQP hx)), mul_assoc] using h Q (hQP.trans (subset_insert q P))
    let B : Set ℕ := {n ∈ A | E q n}
    have hB := ih B (c * w q) (d * w q) fun Q hQP ↦ by
      have hj := h (insert q Q) (insert_subset_insert q hQP)
      rw [show {n ∈ A | ∀ r ∈ insert q Q, E r n} = {n ∈ B | ∀ r ∈ Q, E r n} by ext n; simp only [B, mem_ofPred_eq, forall_mem_insert]; tauto,
        prod_insert (fun hx ↦ hq (hQP hx)), prod_insert hq, if_pos (mem_insert_self ..)] at hj
      have f : (∏ r ∈ P, if r ∈ insert q Q then w r else u r) = ∏ r ∈ P, if r ∈ Q then w r else u r :=
        prod_congr rfl fun r a ↦ by simp [show r ≠ q from fun e ↦ hq (e ▸ a)]
      simpa only [f, mul_assoc] using hj
    have v : {n ∈ B | ∀ r ∈ P, ¬ E r n} ⊆ {n ∈ A | ∀ r ∈ P, ¬ E r n} := fun _ hn ↦ ⟨hn.1.1, hn.2⟩
    have hd := o v hA hB
    rw [show {n ∈ A | ∀ r ∈ P, ¬ E r n} \ {n ∈ B | ∀ r ∈ P, ¬ E r n} = {n ∈ A | ∀ r ∈ insert q P, ¬ E r n} by
      ext n; simp only [B, Set.mem_sdiff, mem_ofPred_eq, forall_mem_insert]; tauto] at hd
    rw [prod_insert hq, prod_insert hq]; convert hd using 1; ring

def pV (q : Primes) := q.1

lemma fL (Q : Finset Primes) : (lv Q).primeFactors = Q.image pV := by
  rw [show lv Q = ∏ p ∈ Q.image pV, p by rw [prod_image (g := pV) (fun _ _ _ _ h ↦ Subtype.ext h)]; rfl, Nat.primeFactors_prod]
  intro p hp; obtain ⟨q, _, rfl⟩ := mem_image.mp hp; exact q.2

lemma dW {b m : ℕ} (h : ∀ u v : ℕ, 1 < u → b ≠ v ^ u) (hm : Odd m) (Q : Finset Primes) :
    1 / (kD (b ^ m : ℕ) (lv Q) : ℝ) = (if b.squarefreePart ≡ 1 [MOD 4] ∧ b.squarefreePart ∣ lv Q ∧ p2 ∈ Q then 2 else 1) * ∏ q ∈ Q, w m q := by
  let D := b.squarefreePart; have o : b ≠ 0 := by simpa using h 2 0 (by decide)
  have z : ¬ 2 ∣ m := by obtain ⟨t, rfl⟩ := hm; omega
  have l {q : ℕ} (hq : q.Prime) : (∃ c : ℤ, c ^ q = (b ^ m : ℕ)) ↔ q ∣ m :=
    ⟨fun ⟨c, j⟩ ↦ by
      have j' : c.natAbs ^ q = b ^ m := by simpa using congrArg Int.natAbs j
      by_contra hn
      have y (p : ℕ) : q ∣ b.factorization p := (hq.dvd_mul.mp ((by
        simpa [Nat.factorization_pow] using congrArg (fun n : ℕ ↦ n.factorization p) j' : q * c.natAbs.factorization p = m * b.factorization p) ▸
        dvd_mul_right q _)).resolve_left hn
      exact h q (∏ p ∈ b.primeFactors, p ^ (b.factorization p / q)) hq.one_lt
        (by rw [← prod_pow]; exact (Nat.prod_primeFactors_pow_factorization o).trans (prod_congr rfl fun p _ ↦ by rw [← pow_mul, Nat.div_mul_cancel (y p)])),
     fun ⟨t, f⟩ ↦ ⟨(b : ℤ) ^ t, by subst f; push_cast; rw [← pow_mul, mul_comm]⟩⟩
  have h1 : (∃ β : CyclotomicField (lv Q) ℚ, β ^ 2 = ((b ^ m : ℕ) : ℤ)) ↔ D ≡ 1 [MOD 4] ∧ D ∣ lv Q := by
    let s := ∏ p ∈ b.primeFactors, p ^ (b.factorization p / 2)
    have hb : b = D * s ^ 2 := by
      dsimp only [D]; rw [Nat.squarefreePart, Nat.prod_factorization_eq_prod_primeFactors, show s ^ 2 = _ from (prod_pow ..).symm, ← prod_mul_distrib]
      exact (Nat.prod_primeFactors_pow_factorization o).trans (prod_congr rfl fun p _ ↦ by rw [← pow_mul, ← pow_add]; congr 1; omega)
    obtain ⟨t, f⟩ := hm
    have ha : b ^ m = D * (s * b ^ t) ^ 2 := by rw [f, pow_succ, mul_pow, ← pow_mul, mul_comm t 2, ← mul_assoc, ← hb, mul_comm]
    rw [sC (fun ⟨c, j⟩ ↦ z ((l prime_two).1 ⟨c, by rw [sq, ← j]⟩)) (Int.squarefree_natCast.mpr b.squarefree_squarefreePart)
      (by exact_mod_cast ha : ((b ^ m : ℕ) : ℤ) = (D : ℤ) * ((s * b ^ t : ℕ) : ℤ) ^ 2) (sL Q)]
    change ((D : ℤ) % 4 = 1 ∧ D ∣ lv Q) ↔ D % 4 = 1 % 4 ∧ D ∣ lv Q; norm_cast
  let k := lv Q; let a : ℤ := (b ^ m : ℕ); let ex := D ≡ 1 [MOD 4] ∧ D ∣ k; let e : ℕ := if ex ∧ p2 ∈ Q then 2 else 1
  have h3 : kM a k = e * ∏ q ∈ Q, (if q.1 ∣ m then q.1 else 1) := by
    rw [kM, prod_filter, fL, prod_image (g := pV) (fun _ _ _ _ h ↦ Subtype.ext h)]; dsimp only [pV]
    have f (q : Primes) : (if (if q.1 = 2 then ∃ β : CyclotomicField k ℚ, β ^ 2 = a else ∃ c : ℤ, c ^ q.1 = a) then q.1 else 1) =
        (if q = p2 then (if ex then 2 else 1) else 1) * (if q.1 ∣ m then q.1 else 1) := by
      by_cases h2 : q = p2
      · subst q; change (if (if (2 : ℕ) = 2 then _ else _) then 2 else 1) = (if p2 = p2 then (if ex then 2 else 1) else 1) * (if 2 ∣ m then 2 else 1)
        simp only [↓reduceIte, if_neg z, mul_one]; exact if_congr h1 rfl rfl
      · simp only [if_neg (fun e ↦ h2 (Subtype.ext e)), if_neg h2, one_mul]; exact if_congr (l q.2) rfl rfl
    calc _ = ∏ q ∈ Q, (if q = p2 then (if ex then 2 else 1) else 1) * (if q.1 ∣ m then q.1 else 1) := prod_congr rfl fun q _ ↦ f q
      _ = _ := by rw [prod_mul_distrib, prod_ite_eq']; by_cases hx : ex <;> by_cases h2 : p2 ∈ Q <;> simp [e, hx, h2]
  have hdeg := dM (a := a) (by dsimp [a]; exact_mod_cast pow_ne_zero m o) (sL Q)
  rw [h3, dP] at hdeg; have hreal := congrArg (fun n : ℕ ↦ (n : ℝ)) hdeg
  have d (q : Primes) : ((q.1 - 1 : ℕ) : ℝ) = (q.1 : ℝ) - 1 := by rw [Nat.cast_sub q.2.one_le, Nat.cast_one]
  simp only [cast_prod, Nat.cast_mul, d] at hreal
  have h4 : (0 : ℝ) < ∏ q ∈ Q, ((q.1 : ℝ) * ((q.1 : ℝ) - 1)) := prod_pos fun q _ ↦ by
    have : (1 : ℝ) < q.1 := by exact_mod_cast q.2.one_lt
    exact mul_pos (by linarith) (by linarith)
  have h5 : (kD a k : ℝ) ≠ 0 := fun hz ↦ by rw [hz, zero_mul] at hreal; linarith
  have r (q : Primes) : w m q = ((if q.1 ∣ m then q.1 else 1 : ℕ) : ℝ) / ((q.1 : ℝ) * ((q.1 : ℝ) - 1)) := by
    have : (1 : ℝ) < q.1 := by exact_mod_cast q.2.one_lt
    unfold w; split_ifs <;> push_cast <;> field_simp
  rw [prod_congr rfl fun q _ ↦ r q, prod_div_distrib,
    show (if D ≡ 1 [MOD 4] ∧ D ∣ lv Q ∧ p2 ∈ Q then 2 else 1 : ℝ) = e by simp [e, ex, k, and_assoc],
    ← mul_div_assoc, div_eq_div_iff h5 h4.ne']
  simpa [mul_comm, mul_left_comm, mul_assoc] using hreal.symm

lemma eD {a a₀ b : ℤ} (e : a = a₀ * b ^ 2) (f : ∀ n m, m ≠ 1 → a ≠ n ^ m)
    (g : Squarefree a₀) (h : ¬ a₀ ≡ 1 [ZMOD 4]) {k : ℕ} (j : Squarefree k) : kD a k = k * k.totient := by
  have o : a ≠ 0 := by simpa using f 0 2 (by decide)
  have d : kM a k = 1 := prod_eq_one fun q hq ↦ by
    obtain ⟨hq', hP⟩ := mem_filter.mp hq; by_cases h2 : q = 2
    · subst h2; simp only [↓reduceIte] at hP
      have := ((sC (fun ⟨c, hc⟩ ↦ f c 2 (by decide) (by rw [hc, sq])) g e j).mp hP).1
      exact absurd (show a₀ ≡ 1 [ZMOD 4] by change a₀ % 4 = 1 % 4; omega) h
    · simp only [h2, ↓reduceIte] at hP; obtain ⟨c, hc⟩ := hP; exact absurd hc.symm (f c q (mem_primeFactors.mp hq').1.ne_one)
  simpa [d] using dM o j

lemma aS (a : ℤ) (w u : Primes → ℝ) (P : Finset Primes) (c d : ℝ)
    (h : ∀ Q ⊆ P, {p : ℕ | (p.Prime ∧ (a : ZMod p) ≠ 0) ∧ ∀ q ∈ Q, q.1 ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q.1) = 1}.HasDensity
      (c * ∏ q ∈ Q, w q + d * ∏ q ∈ P, (if q ∈ Q then w q else u q)) {p | p.Prime}) :
    {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧ ∀ q ∈ P, q.1 ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q.1) ≠ 1}.HasDensity
      (c * ∏ q ∈ P, (1 - w q) + d * ∏ q ∈ P, (u q - w q)) {p | p.Prime} := by
  simpa only [mem_ofPred_eq, not_and, and_assoc] using
    mS {p | Nat.Prime p} (fun q p ↦ q.1 ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q.1) = 1) w u P {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0} c d h

end K

open Polynomial IntermediateField Filter Finset ZMod K
open Nat (Primes prime_two mem_primeFactors prime_of_mem_primeFactors dvd_of_mem_primeFactors prod_primeFactors_of_squarefree cast_prod)
open Subtype (ext)
open scoped Topology Classical

theorem parts_ii_h1_h1 :
    ∀ a a₀ b : ℤ, a = a₀ * b ^ 2 → (∀ n m, m ≠ 1 → a ≠ n ^ m) →
      Squarefree a₀ → ¬a₀ ≡ 1 [ZMOD 4] → ∀ P : Finset Primes,
      {p : ℕ | (p.Prime ∧ (a : ZMod p) ≠ 0) ∧ ∀ q ∈ P, (q.val ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q.val) = 1)}.HasDensity
        (∏ q ∈ P, (1 / ((q.val : ℝ) * (q.val - 1 : ℝ)))) {p | p.Prime} := by
  intro a a₀ b ha hn hs hd P
  have hj := jn a (by simpa using hn 0 2 (by decide)) P
  rw [eD ha hn hs hd (sL P), dP P,
    show ((∏ q ∈ P, q.1 * (q.1 - 1) : ℕ) : ℝ) = ∏ q ∈ P, ((q.1 : ℝ) * (q.1 - 1 : ℝ)) by
      rw [cast_prod]; exact prod_congr rfl fun q _ ↦ by rw [Nat.cast_mul, Nat.cast_sub q.2.one_le, Nat.cast_one]] at hj
  simpa only [one_div, prod_inv_distrib] using hj

theorem parts_ii_h1 :
    ∀ a a_0 b : ℤ, a = a_0 * b ^ 2 → (∀ n m, m ≠ 1 → a ≠ n ^ m) → Squarefree a_0 →
      ¬a_0 ≡ 1 [ZMOD 4] → ∀ P : Finset Primes,
      {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧
        ∀ q ∈ P, q.val ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q.val) ≠ 1}.HasDensity
        (∏ q ∈ P, (1 - 1 / ((q.val : ℝ) * (q.val - 1 : ℝ)))) {p | p.Prime} := by
  intro a a₀ b ha hn hs hd P
  simpa only [one_mul, zero_mul, add_zero] using aS a (fun q ↦ 1 / ((q.1 : ℝ) * (q.1 - 1 : ℝ))) (fun _ ↦ 1) P 1 0
    (fun Q _ ↦ by simpa using parts_ii_h1_h1 a a₀ b ha hn hs hd Q)

theorem power_modeq_one_h1 :
    ∀ a m b : ℕ, a = b ^ m → (∀ u v, 1 < u → b ≠ v ^ u) →
      1 < m → Odd m → b.squarefreePart ≡ 1 [MOD 4] → ∀ P : Finset Primes,
      (∀ q : Primes, q.val ∣ 2 * b.squarefreePart → q ∈ P) →
      {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧
        ∀ q ∈ P, q.val ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q.val) ≠ 1}.HasDensity
        ((∏ q ∈ P, if q.val ∣ m then 1 - 1 / (q.val - 1 : ℝ) else 1 - 1 / ((q.val : ℝ) * (q.val - 1 : ℝ))) *
          ArtinPrimitiveRootsConjecture.entanglementFactor b m)
        {p | p.Prime} := by
  intro a m b ha hb _ hm hd P hP; subst a
  have o : b ≠ 0 := by simpa using hb 2 0 (by decide)
  have z : ¬ 2 ∣ m := by obtain ⟨t, rfl⟩ := hm; omega
  let D := b.squarefreePart
  have f (Q : Finset Primes) : (∀ q : Primes, q.1 ∣ 2 * D → q ∈ Q) ↔ D ∣ lv Q ∧ p2 ∈ Q := by
    have c (q : Primes) : q.1 ∣ lv Q ↔ q ∈ Q := by
      rw [← show q.1 ∈ (lv Q).primeFactors ↔ q.1 ∣ lv Q by simp [mem_primeFactors, q.2, (sL Q).ne_zero], fL]
      exact ⟨fun h ↦ by obtain ⟨r, hr, he⟩ := mem_image.mp h; exact (ext he : r = q) ▸ hr, fun h ↦ mem_image.mpr ⟨q, h, rfl⟩⟩
    refine ⟨fun h ↦ ⟨?_, h p2 (dvd_mul_right ..)⟩, fun ⟨hD, h2⟩ q hq ↦ (q.2.dvd_mul.mp hq).elim
      (fun h ↦ (ext ((Nat.prime_dvd_prime_iff_eq q.2 prime_two).1 h) : q = p2) ▸ h2) (fun h ↦ (c q).1 (h.trans hD))⟩
    dsimp only [D]; rw [← prod_primeFactors_of_squarefree b.squarefree_squarefreePart]
    exact prod_dvd_of_isRelPrime (fun p hp r hr hne ↦ Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (prime_of_mem_primeFactors hp) (prime_of_mem_primeFactors hr)).2 hne))
      fun p hp ↦ (c ⟨p, prime_of_mem_primeFactors hp⟩).2 (h _ (dvd_mul_of_dvd_right (dvd_of_mem_primeFactors hp) _))
  have hs := aS (b ^ m : ℕ) (w m) (fun q ↦ if q.1 ∣ 2 * D then 0 else 1) P 1 1 (fun Q hQ ↦ by
    have h := jn (b ^ m : ℕ) (by exact_mod_cast pow_ne_zero m o) Q
    rw [dW hb hm Q] at h; simp only [hd, true_and] at h
    have n : (∏ q ∈ P, (if q ∈ Q then w m q else if q.1 ∣ 2 * D then 0 else 1)) = if D ∣ lv Q ∧ p2 ∈ Q then ∏ q ∈ Q, w m q else 0 := by
      by_cases H : ∀ q : Primes, q.1 ∣ 2 * D → q ∈ Q
      · rw [if_pos ((f Q).mp H)]
        calc _ = ∏ q ∈ P, (if q ∈ Q then w m q else 1) := prod_congr rfl fun q _ ↦ by
              by_cases hq : q ∈ Q
              · simp [hq]
              · simp [hq, show ¬ q.1 ∣ 2 * D from fun d ↦ hq (H q d)]
          _ = _ := by rw [← prod_filter]; congr 1; ext r; exact ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨hQ h, h⟩⟩
      · rw [if_neg (fun hc ↦ H ((f Q).mpr hc))]; push Not at H; obtain ⟨q, hqd, hq⟩ := H
        exact prod_eq_zero (hP q hqd) (by simp [hq, hqd])
    rw [n]; by_cases hc : D ∣ lv Q ∧ p2 ∈ Q <;> simpa [D, hc, two_mul] using h)
  have l : (∏ q ∈ P, (1 - w m q)) + (∏ q ∈ P, ((if q.1 ∣ 2 * D then 0 else 1) - w m q)) =
      (∏ q ∈ P, (1 - w m q)) * ArtinPrimitiveRootsConjecture.entanglementFactor b m := by
    let r (p : ℕ) : ℝ := if p ∣ m then 1 / (2 - p : ℝ) else 1 / (1 + p - p ^ 2 : ℝ)
    have k : ¬ 2 ∣ D := by change b.squarefreePart % 4 = 1 % 4 at hd; dsimp [D]; omega
    have pt (q : Primes) : ((if q.1 ∣ 2 * D then 0 else 1) - w m q) =
        (1 - w m q) * (if q = p2 then (-1 : ℝ) else 1) * (if q.1 ∣ D then r q.1 else 1) := by
      by_cases h2 : q = p2
      · subst q; norm_num [w, z, k]
      · have hn2 := (Nat.prime_dvd_prime_iff_eq q.2 prime_two).not.mpr (fun e ↦ h2 (ext e))
        have y : (2 : ℝ) < q.1 := by exact_mod_cast (show 2 < q.1 by have := q.2.two_le; have : q.1 ≠ 2 := fun e ↦ h2 (ext e); omega)
        by_cases hqD : q.1 ∣ D
        · simp only [q.2.dvd_mul, hn2, false_or, hqD, h2, if_false, if_true, zero_sub, mul_one]; unfold w r
          split_ifs <;> field_simp [show (q.1 : ℝ) ≠ 0 by linarith, show (q.1 : ℝ) - 1 ≠ 0 by linarith,
            show 2 - (q.1 : ℝ) ≠ 0 by linarith, show 1 + (q.1 : ℝ) - (q.1 : ℝ) ^ 2 ≠ 0 by nlinarith [sq_nonneg ((q.1 : ℝ) - 2)]] <;> ring
        · simp [q.2.dvd_mul, hn2, hqD, h2]
    rw [prod_congr rfl fun q _ ↦ pt q, prod_mul_distrib, prod_mul_distrib, prod_ite_eq', if_pos (hP p2 (dvd_mul_right ..)),
      show (∏ q ∈ P, if q.1 ∣ D then r q.1 else 1) = ∏ p ∈ D.primeFactors, r p by
        rw [← prod_filter, ← show (P.filter (fun q ↦ q.1 ∣ D)).image pV = D.primeFactors by
          ext p; exact ⟨fun hp ↦ by obtain ⟨q, hq, rfl⟩ := mem_image.mp hp; exact mem_primeFactors.mpr ⟨q.2, (mem_filter.mp hq).2, b.squarefreePart_ne_zero⟩,
            fun hp ↦ by obtain ⟨hp', hd', _⟩ := mem_primeFactors.mp hp; exact mem_image.mpr ⟨⟨p, hp'⟩, mem_filter.mpr ⟨hP _ (dvd_mul_of_dvd_right hd' _), hd'⟩, rfl⟩⟩,
          prod_image (g := pV) (fun _ _ _ _ h ↦ ext h)]; rfl]
    have j : m ≠ 0 := fun hz ↦ z (hz ▸ dvd_zero 2)
    have hD0 := b.squarefreePart_ne_zero; have s : D.gcd m ≠ 0 := Nat.gcd_ne_zero_right j
    unfold r ArtinPrimitiveRootsConjecture.entanglementFactor
    rw [prod_ite, show D.primeFactors.filter (· ∣ m) = (D.gcd m).primeFactors by ext p; simp only [mem_filter, mem_primeFactors, Nat.dvd_gcd_iff]; tauto,
      show D.primeFactors.filter (fun p ↦ ¬ p ∣ m) = D.primeFactors \ m.primeFactors by ext p; simp only [mem_filter, Finset.mem_sdiff, mem_primeFactors]; tauto]
    dsimp only [D]; ring
  simp only [one_mul, l] at hs
  simpa only [w, apply_ite (fun x : ℝ ↦ 1 - x), Int.cast_natCast] using hs

theorem power_not_modeq_one_h1 :
    ∀ a m b : ℕ, a = b ^ m → (∀ u v, 1 < u → b ≠ v ^ u) →
      1 < m → Odd m → (¬ b.squarefreePart ≡ 1 [MOD 4]) → ∀ P : Finset Primes,
      {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧
        ∀ q ∈ P, q.val ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q.val) ≠ 1}.HasDensity
        (∏ q ∈ P, if q.val ∣ m then 1 - 1 / (q.val - 1 : ℝ) else 1 - 1 / ((q.val : ℝ) * (q.val - 1 : ℝ)))
        {p | p.Prime} := by
  intro a m b ha hb _ hm hd P; subst a
  have o : b ≠ 0 := by simpa using hb 2 0 (by decide)
  simpa only [one_mul, zero_mul, add_zero, w, apply_ite (fun x : ℝ ↦ 1 - x), Int.cast_natCast] using
    aS (b ^ m : ℕ) (w m) (fun _ ↦ 1) P 1 0 (fun Q _ ↦ by
      have h := jn (b ^ m : ℕ) (by exact_mod_cast pow_ne_zero m o) Q
      rw [dW hb hm Q, if_neg (fun hh ↦ hd hh.1), one_mul] at h; simpa using h)

end

end OMA_ArtinDensity

theorem OMA.solution : OMA.R_ArtinPrimitiveRootsConjecture_conditional_artin_primitive_roots_parts_ii_R1.H1 :=
  OMA_ArtinDensity.parts_ii_h1
