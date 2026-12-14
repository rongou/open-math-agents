import OMAStatements.S_mo_392723
import Mathlib

namespace OMA.MO392723
open MeasureTheory Complex OMA.S_mo_392723 ComplexConjugate

instance : IsProbabilityMeasure angle := ⟨by simp [angle]⟩
instance : NullSingletonClass angle := by unfold angle; infer_instance

noncomputable def e (t : ℝ) : ℂ := exp (2 * Real.pi * t * I)

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  rw [show (2 : ℂ) * Real.pi * t * I = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma continuous_e : Continuous e := by
  unfold e; fun_prop

lemma out_zero (w : ℂ) (r : ℝ) (hr : 0 < r) (hw : r < ‖w‖) :
    (∮ z in C(0, r), (z - w)⁻¹) = 0 := by
  apply DiffContOnCl.circleIntegral_eq_zero hr.le
  apply DifferentiableOn.diffContOnCl
  rw [closure_ball _ hr.ne']
  apply DifferentiableOn.inv (differentiableOn_id.sub_const w)
  intro z hz h
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have : z = w := sub_eq_zero.1 h
  rw [this] at hz; linarith

lemma poisson_interval (c : ℂ) (r : ℝ) (hr : 0 < r) (hc : ‖c‖ ≠ r) :
    ∫ θ in (0:ℝ)..2 * Real.pi, 1 / ‖c + circleMap 0 r θ‖ ^ 2 =
      2 * Real.pi / |r ^ 2 - ‖c‖ ^ 2| := by
  by_cases c0 : c = 0
  · subst c0
    simp [abs_of_pos hr]
    field_simp
  have hcc : conj c ≠ 0 := by simpa using c0
  have hrc : (r : ℂ) ^ 2 - (‖c‖ : ℂ) ^ 2 ≠ 0 := by
    intro h
    have : r ^ 2 - ‖c‖ ^ 2 = 0 := by exact_mod_cast h
    have h2 : (r - ‖c‖) * (r + ‖c‖) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact hc (by linarith)
    · have := norm_nonneg c; linarith
  set w : ℂ := -(r ^ 2 / conj c) with hw
  have hnw : ‖w‖ = r ^ 2 / ‖c‖ := by
    rw [hw, norm_neg, norm_div, Complex.norm_conj, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 c0
  -- integrand identity
  have hpt : ∀ θ : ℝ, deriv (circleMap 0 r) θ •
      (((r : ℂ) ^ 2 - (‖c‖ : ℂ) ^ 2)⁻¹ * ((circleMap 0 r θ - -c)⁻¹ - (circleMap 0 r θ - w)⁻¹)) =
      I * ((1 / ‖c + circleMap 0 r θ‖ ^ 2 : ℝ) : ℂ) := by
    intro θ
    rw [deriv_circleMap]
    set z := circleMap 0 r θ with hzdef
    have hz : ‖z‖ = r := by rw [hzdef, norm_circleMap_zero, abs_of_pos hr]
    have hz0 : z ≠ 0 := by
      intro h; rw [h, norm_zero] at hz; linarith
    have hzc : z * conj z = (r : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; push_cast; ring
    have hcc' : c * conj c = (‖c‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    have hcz : z + c ≠ 0 := by
      intro h
      have : c = -z := by linear_combination h
      rw [this, norm_neg, hz] at hc; exact hc rfl
    have hcz' : c + z ≠ 0 := by rwa [add_comm]
    have hconjz : conj z = (r : ℂ) ^ 2 / z := by
      rw [eq_div_iff hz0, mul_comm]; exact hzc
    have hzw : conj c * z + (r : ℂ) ^ 2 ≠ 0 := by
      intro h
      have h1 : z = -((r : ℂ) ^ 2 / conj c) := by
        field_simp; linear_combination h
      have h2 : ‖z‖ = r ^ 2 / ‖c‖ := by
        rw [h1, norm_neg, norm_div, Complex.norm_conj, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hr]
      rw [hz] at h2
      apply hc
      field_simp at h2
      nlinarith
    have hrc' : (r : ℂ) ^ 2 - c * conj c ≠ 0 := by rwa [hcc']
    have hnorm : ((‖c + z‖ : ℝ) : ℂ) ^ 2 = (c + z) * (conj c + (r : ℂ) ^ 2 / z) := by
      rw [← hconjz, ← map_add, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    push_cast
    rw [hnorm, ← hcc', hw, sub_neg_eq_add, sub_neg_eq_add]
    set u := conj c with hu
    set P := (z + c)⁻¹ with hPdef
    set Q := (u * z + (r : ℂ) ^ 2)⁻¹ with hQdef
    have hP : (z + c) * P = 1 := mul_inv_cancel₀ hcz
    have hQ : (u * z + (r : ℂ) ^ 2) * Q = 1 := mul_inv_cancel₀ hzw
    have hR : ((r : ℂ) ^ 2 - c * u)⁻¹ * ((r : ℂ) ^ 2 - c * u) = 1 := inv_mul_cancel₀ hrc'
    have hQ' : (z + (r : ℂ) ^ 2 / u)⁻¹ = Q * u := by
      rw [show z + (r : ℂ) ^ 2 / u = (u * z + (r : ℂ) ^ 2) * u⁻¹ by field_simp <;> ring,
        mul_inv, inv_inv]
    have hRHS : 1 / ((c + z) * (u + (r : ℂ) ^ 2 / z)) = z * P * Q := by
      rw [show u + (r : ℂ) ^ 2 / z = (u * z + (r : ℂ) ^ 2) * z⁻¹ by field_simp <;> ring,
        add_comm c z, one_div, mul_inv, mul_inv, inv_inv]
      ring
    rw [hQ', hRHS]
    linear_combination (z * I * P * Q) * hR + (z * I * ((r : ℂ) ^ 2 - c * u)⁻¹ * (-P)) * hQ +
      (z * I * ((r : ℂ) ^ 2 - c * u)⁻¹ * Q * u) * hP
  have hint : (∮ z in C(0, r), ((r : ℂ) ^ 2 - (‖c‖ : ℂ) ^ 2)⁻¹ * ((z - -c)⁻¹ - (z - w)⁻¹)) =
      I * ((∫ θ in (0:ℝ)..2 * Real.pi, 1 / ‖c + circleMap 0 r θ‖ ^ 2 : ℝ) : ℂ) := by
    rw [circleIntegral]
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  have hci : ∀ p : ℂ, ‖p‖ ≠ r → CircleIntegrable (fun z => (z - p)⁻¹) 0 r := by
    intro p hp
    apply ContinuousOn.circleIntegrable hr.le
    apply ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const)
    intro z hz h
    rw [mem_sphere_zero_iff_norm] at hz
    have : z = p := sub_eq_zero.1 h
    rw [this] at hz; exact hp hz
  have hwr : ‖w‖ ≠ r := by
    rw [hnw]; intro h; apply hc; field_simp at h; nlinarith
  have hci1 : CircleIntegrable (fun z => (z - -c)⁻¹) 0 r := hci _ (by rwa [norm_neg])
  have hci2 : CircleIntegrable (fun z => (z - w)⁻¹) 0 r := hci _ hwr
  rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub hci1 hci2] at hint
  set X := ∫ θ in (0:ℝ)..2 * Real.pi, 1 / ‖c + circleMap 0 r θ‖ ^ 2 with hX
  rcases lt_or_gt_of_ne hc with hlt | hgt
  · rw [circleIntegral.integral_sub_inv_of_mem_ball (by simpa using hlt),
      out_zero w r hr (by rw [hnw, lt_div_iff₀ hcpos]; nlinarith)] at hint
    have hpos : 0 < r ^ 2 - ‖c‖ ^ 2 := by nlinarith
    rw [abs_of_pos hpos]
    have key : ((X : ℝ) : ℂ) = ((2 * Real.pi / (r ^ 2 - ‖c‖ ^ 2) : ℝ) : ℂ) := by
      apply mul_left_cancel₀ I_ne_zero
      rw [← hint]; push_cast; field_simp <;> ring
    exact_mod_cast key
  · have hwin : w ∈ Metric.ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, hnw, div_lt_iff₀ hcpos]; nlinarith
    rw [out_zero (-c) r hr (by rwa [norm_neg]),
      circleIntegral.integral_sub_inv_of_mem_ball hwin] at hint
    have hneg : r ^ 2 - ‖c‖ ^ 2 < 0 := by nlinarith
    rw [abs_of_neg hneg]
    have key : ((X : ℝ) : ℂ) = ((2 * Real.pi / (-(r ^ 2 - ‖c‖ ^ 2)) : ℝ) : ℂ) := by
      apply mul_left_cancel₀ I_ne_zero
      rw [← hint]; push_cast; field_simp <;> ring
    exact_mod_cast key

lemma poisson (c : ℂ) (r : ℝ) (hr : 0 < r) (hc : ‖c‖ ≠ r) :
    ∫⁻ t, ENNReal.ofReal (1 / ‖c + r * e t‖ ^ 2) ∂angle =
      ENNReal.ofReal (1 / |r ^ 2 - ‖c‖ ^ 2|) := by
  have hne : ∀ t, c + r * e t ≠ 0 := by
    intro t h
    have : c = -(r * e t) := by linear_combination h
    apply hc
    rw [this, norm_neg, norm_mul, norm_e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      mul_one]
  have hcont : Continuous fun t => 1 / ‖c + r * e t‖ ^ 2 := by
    have := continuous_e
    exact continuous_const.div (by fun_prop)
      (fun t => by have := norm_pos_iff.2 (hne t); positivity)
  rw [angle, ← ofReal_integral_eq_lintegral_ofReal
    ((hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
    (ae_of_all _ (fun t => by positivity))]
  congr 1
  rw [← intervalIntegral.integral_of_le zero_le_one]
  set F := fun θ : ℝ => 1 / ‖c + circleMap 0 r θ‖ ^ 2 with hF
  have h2 : ∫ t in (0:ℝ)..1, 1 / ‖c + r * e t‖ ^ 2 = ∫ t in (0:ℝ)..1, F (2 * Real.pi * t) := by
    apply intervalIntegral.integral_congr
    intro t _
    simp only [hF, circleMap, e, zero_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [h2, intervalIntegral.integral_comp_mul_left F (by positivity : (2 * Real.pi) ≠ 0)]
  simp only [mul_zero, mul_one, hF]
  rw [poisson_interval c r hr hc, smul_eq_mul]
  field_simp

noncomputable abbrev P (m : ℕ) : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => angle

lemma lintegral_cons {k : ℕ} (F : (Fin (k + 1) → ℝ) → ENNReal) (hF : Measurable F) :
    ∫⁻ θ, F θ ∂(P (k + 1)) = ∫⁻ ψ, ∫⁻ t, F (Fin.cons t ψ) ∂angle ∂(P k) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => angle) 0).symm
  rw [← h.lintegral_comp hF]
  rw [lintegral_prod_symm (fun p => F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0).symm p))
    (hF.comp (MeasurableEquiv.measurable _)).aemeasurable]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
  rfl

lemma measurable_cons_left {k : ℕ} (ψ : Fin k → ℝ) :
    Measurable (fun t : ℝ => (Fin.cons t ψ : Fin (k + 1) → ℝ)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.cons_zero]; exact measurable_id'
  · simp

lemma measure_cons {k : ℕ} (A : Set (Fin (k + 1) → ℝ)) (hA : MeasurableSet A) :
    P (k + 1) A = ∫⁻ ψ, angle {t | (Fin.cons t ψ : Fin (k + 1) → ℝ) ∈ A} ∂(P k) := by
  rw [← lintegral_indicator_one hA, lintegral_cons _ (measurable_one.indicator hA)]
  congr 1; ext ψ
  exact lintegral_indicator_one (μ := angle) (measurable_cons_left ψ hA)

lemma re_e_mul (z : ℂ) (t : ℝ) : (e t * z).re = ‖z‖ * Real.cos (2 * Real.pi * t + arg z) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  unfold e
  rw [mul_left_comm, ← Complex.exp_add,
    show 2 * (Real.pi : ℂ) * t * I + arg z * I = ((2 * Real.pi * t + arg z : ℝ) : ℂ) * I by
      push_cast; ring,
    Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

lemma null_re (z : ℂ) (hz : z ≠ 0) (κ : ℝ) : angle {t | (e t * z).re = κ} = 0 := by
  rcases Set.eq_empty_or_nonempty {t | (e t * z).re = κ} with h | ⟨t0, ht0⟩
  · rw [h, measure_empty]
  apply measure_mono_null _ (((Set.countable_range (fun k : ℤ => (k : ℝ) + t0)).union
    (Set.countable_range (fun k : ℤ => (k : ℝ) - t0 - arg z / Real.pi))).measure_zero angle)
  intro t ht
  simp only [Set.mem_setOf_eq] at ht ht0
  rw [re_e_mul] at ht ht0
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hcos : Real.cos (2 * Real.pi * t0 + arg z) = Real.cos (2 * Real.pi * t + arg z) :=
    (mul_left_cancel₀ hzn.ne' (ht.trans ht0.symm)).symm
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2pi : 2 * Real.pi ≠ 0 := by positivity
  obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 hcos
  · refine Or.inl ⟨k, ?_⟩
    show (k : ℝ) + t0 = t
    apply mul_right_cancel₀ h2pi
    linear_combination -hk
  · refine Or.inr ⟨k, ?_⟩
    show (k : ℝ) - t0 - arg z / Real.pi = t
    have h1 : arg z / Real.pi * Real.pi = arg z := div_mul_cancel₀ _ hpi
    apply mul_right_cancel₀ h2pi
    linear_combination -hk - 2 * h1

lemma null_eq (w : ℂ) (r : ℝ) (hr : 0 < r) : angle {t | (r : ℂ) * e t = w} = 0 := by
  apply measure_mono_null _ (null_re 1 one_ne_zero (w / r).re)
  intro t ht
  simp only [Set.mem_setOf_eq] at ht ⊢
  rw [mul_one, ← ht, mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne')]

lemma normsq_add (r : ℝ) (t : ℝ) (R : ℂ) :
    ‖(r : ℂ) * e t + R‖ ^ 2 = r ^ 2 + ‖R‖ ^ 2 + 2 * r * (e t * conj R).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
    Complex.normSq_mul, Complex.normSq_ofReal]
  have h2 : ((r : ℂ) * e t * conj R).re = r * (e t * conj R).re := by
    rw [mul_assoc, Complex.re_ofReal_mul]
  have : Complex.normSq (e t) = 1 := by rw [Complex.normSq_eq_norm_sq, norm_e, one_pow]
  rw [h2, this]; ring

lemma null_norm (R : ℂ) (hR : R ≠ 0) (r b : ℝ) (hr : 0 < r) :
    angle {t | ‖(r : ℂ) * e t + R‖ = b} = 0 := by
  apply measure_mono_null _
    (null_re (conj R) (by simpa using hR) ((b ^ 2 - r ^ 2 - ‖R‖ ^ 2) / (2 * r)))
  intro t ht
  simp only [Set.mem_setOf_eq] at ht ⊢
  have := normsq_add r t R
  rw [ht] at this
  rw [eq_div_iff (by positivity)]
  linarith

noncomputable def S {m : ℕ} (c : Fin m → ℝ) (θ : Fin m → ℝ) : ℂ := ∑ i, (c i : ℂ) * e (θ i)

lemma continuous_S {m : ℕ} (c : Fin m → ℝ) : Continuous (S c) := by
  unfold S
  exact continuous_finset_sum _
    (fun i _ => continuous_const.mul (continuous_e.comp (continuous_apply i)))

lemma S_cons {k : ℕ} (c : Fin (k + 1) → ℝ) (t : ℝ) (ψ : Fin k → ℝ) :
    S c (Fin.cons t ψ) = c 0 * e t + S (Fin.tail c) ψ := by
  simp [S, Fin.sum_univ_succ, Fin.tail]

lemma Z_zero {k : ℕ} (c : Fin (k + 1) → ℝ) (hc : ∀ i, 0 < c i) :
    P (k + 1) {ψ | S c ψ = 0} = 0 := by
  rw [measure_cons _ (measurableSet_eq_fun (continuous_S c).measurable measurable_const)]
  have : ∀ ψ : Fin k → ℝ, angle {t | (c 0 : ℂ) * e t + S (Fin.tail c) ψ = 0} = 0 := by
    intro ψ
    apply measure_mono_null _ (null_eq (-S (Fin.tail c) ψ) (c 0) (hc 0))
    intro t ht; simp only [Set.mem_setOf_eq] at ht ⊢; linear_combination ht
  simp only [Set.mem_setOf_eq, S_cons, this, lintegral_zero]

lemma Z_norm {k : ℕ} (c : Fin (k + 2) → ℝ) (hc : ∀ i, 0 < c i) (b : ℝ) :
    P (k + 2) {ψ | ‖S c ψ‖ = b} = 0 := by
  rw [measure_cons _ (measurableSet_eq_fun (continuous_S c).norm.measurable measurable_const)]
  simp only [Set.mem_setOf_eq, S_cons]
  have hae : ∀ᵐ ψ ∂(P (k + 1)), S (Fin.tail c) ψ ≠ 0 := by
    rw [ae_iff]; simpa using Z_zero (Fin.tail c) (fun i => hc _)
  rw [lintegral_congr_ae (g := fun _ => 0) (hae.mono fun ψ hψ => null_norm _ hψ (c 0) b (hc 0))]
  simp

lemma meas_aux (T : ℂ) (b : ℝ) : Measurable fun t => ENNReal.ofReal (1 / ‖T + (b : ℂ) * e t‖ ^ 2) := by
  have h : Continuous fun t => ‖T + (b : ℂ) * e t‖ ^ 2 := by have := continuous_e; fun_prop
  exact ENNReal.measurable_ofReal.comp (measurable_const.div h.measurable)

lemma key_lt (T : ℂ) (b : ℝ) (hb : 0 < b) :
    ∫⁻ t, ENNReal.ofReal ((b ^ 2 - ‖T‖ ^ 2) / ‖(b : ℂ) * e t + T‖ ^ 2) ∂angle =
      if ‖T‖ < b then 1 else 0 := by
  split_ifs with h
  · have hpos : 0 < b ^ 2 - ‖T‖ ^ 2 := by nlinarith [norm_nonneg T]
    have : ∀ t, ENNReal.ofReal ((b ^ 2 - ‖T‖ ^ 2) / ‖(b : ℂ) * e t + T‖ ^ 2) =
        ENNReal.ofReal (b ^ 2 - ‖T‖ ^ 2) * ENNReal.ofReal (1 / ‖T + b * e t‖ ^ 2) := by
      intro t; rw [← ENNReal.ofReal_mul hpos.le, add_comm T, mul_one_div]
    simp_rw [this]
    rw [lintegral_const_mul _ (meas_aux T b), poisson T b hb h.ne, ← ENNReal.ofReal_mul hpos.le,
      abs_of_pos hpos, mul_one_div_cancel hpos.ne', ENNReal.ofReal_one]
  · rw [not_lt] at h
    have : ∀ t, ENNReal.ofReal ((b ^ 2 - ‖T‖ ^ 2) / ‖(b : ℂ) * e t + T‖ ^ 2) = 0 := by
      intro t; apply ENNReal.ofReal_of_nonpos
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      nlinarith [norm_nonneg T]
    simp [this]

lemma key_gt (T : ℂ) (b : ℝ) (hb : 0 < b) :
    ∫⁻ t, ENNReal.ofReal ((‖T‖ ^ 2 - b ^ 2) / ‖(b : ℂ) * e t + T‖ ^ 2) ∂angle =
      if b < ‖T‖ then 1 else 0 := by
  split_ifs with h
  · have hpos : 0 < ‖T‖ ^ 2 - b ^ 2 := by nlinarith [norm_nonneg T]
    have : ∀ t, ENNReal.ofReal ((‖T‖ ^ 2 - b ^ 2) / ‖(b : ℂ) * e t + T‖ ^ 2) =
        ENNReal.ofReal (‖T‖ ^ 2 - b ^ 2) * ENNReal.ofReal (1 / ‖T + b * e t‖ ^ 2) := by
      intro t; rw [← ENNReal.ofReal_mul hpos.le, add_comm T, mul_one_div]
    simp_rw [this]
    rw [lintegral_const_mul _ (meas_aux T b), poisson T b hb h.ne', ← ENNReal.ofReal_mul hpos.le,
      abs_sub_comm, abs_of_pos hpos, mul_one_div_cancel hpos.ne', ENNReal.ofReal_one]
  · rw [not_lt] at h
    have : ∀ t, ENNReal.ofReal ((‖T‖ ^ 2 - b ^ 2) / ‖(b : ℂ) * e t + T‖ ^ 2) = 0 := by
      intro t; apply ENNReal.ofReal_of_nonpos
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      nlinarith [norm_nonneg T]
    simp [this]

lemma meas_G {m : ℕ} (f g : (Fin m → ℝ) → ℝ) (hf : Continuous f) (hg : Continuous g) :
    Measurable fun θ => ENNReal.ofReal (f θ / g θ) :=
  ENNReal.measurable_ofReal.comp (hf.measurable.div hg.measurable)

lemma continuous_tail {m : ℕ} : Continuous (fun θ : Fin (m + 1) → ℝ => Fin.tail θ) :=
  continuous_pi fun i => continuous_apply _

lemma cons_lt {m : ℕ} (q : Fin (m + 1) → ℝ) (hq : 0 < q 0) :
    ∫⁻ θ, ENNReal.ofReal ((q 0 ^ 2 - ‖S (Fin.tail q) (Fin.tail θ)‖ ^ 2) / ‖S q θ‖ ^ 2) ∂(P (m + 1)) =
      P m {ψ | ‖S (Fin.tail q) ψ‖ < q 0} := by
  have hm : Measurable fun θ : Fin (m + 1) → ℝ =>
      ENNReal.ofReal ((q 0 ^ 2 - ‖S (Fin.tail q) (Fin.tail θ)‖ ^ 2) / ‖S q θ‖ ^ 2) :=
    meas_G (fun θ => q 0 ^ 2 - ‖S (Fin.tail q) (Fin.tail θ)‖ ^ 2) (fun θ => ‖S q θ‖ ^ 2)
      (continuous_const.sub (((continuous_S _).comp continuous_tail).norm.pow 2))
      ((continuous_S q).norm.pow 2)
  rw [lintegral_cons _ hm]
  simp only [Fin.tail_cons, S_cons]
  simp_rw [key_lt _ _ hq]
  rw [← lintegral_indicator_one (measurableSet_lt (continuous_S _).norm.measurable measurable_const)]
  congr 1

lemma cons_gt {m : ℕ} (q : Fin (m + 1) → ℝ) (hq : 0 < q 0) :
    ∫⁻ θ, ENNReal.ofReal ((‖S (Fin.tail q) (Fin.tail θ)‖ ^ 2 - q 0 ^ 2) / ‖S q θ‖ ^ 2) ∂(P (m + 1)) =
      P m {ψ | q 0 < ‖S (Fin.tail q) ψ‖} := by
  have hm : Measurable fun θ : Fin (m + 1) → ℝ =>
      ENNReal.ofReal ((‖S (Fin.tail q) (Fin.tail θ)‖ ^ 2 - q 0 ^ 2) / ‖S q θ‖ ^ 2) :=
    meas_G (fun θ => ‖S (Fin.tail q) (Fin.tail θ)‖ ^ 2 - q 0 ^ 2) (fun θ => ‖S q θ‖ ^ 2)
      ((((continuous_S _).comp continuous_tail).norm.pow 2).sub continuous_const)
      ((continuous_S q).norm.pow 2)
  rw [lintegral_cons _ hm]
  simp only [Fin.tail_cons, S_cons]
  simp_rw [key_gt _ _ hq]
  rw [← lintegral_indicator_one (measurableSet_lt measurable_const (continuous_S _).norm.measurable)]
  congr 1

lemma rot_mp {n : ℕ} (j : Fin (n + 1)) :
    MeasurePreserving (fun θ : Fin (n + 1) → ℝ => fun k => θ (j + k)) (P (n + 1)) (P (n + 1)) := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin (n + 1) => angle) (Equiv.addLeft j).symm
  convert h using 1
  ext θ k
  have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (n + 1) => ℝ)
    (Equiv.addLeft j).symm θ ((Equiv.addLeft j) k)
  rw [Equiv.symm_apply_apply] at this
  rw [this]; rfl

lemma sum_identity {N : ℕ} (v : Fin N → ℂ) :
    ∑ j, (‖v j‖ ^ 2 - ‖(∑ i, v i) - v j‖ ^ 2) = (2 - N) * ‖∑ i, v i‖ ^ 2 := by
  set T := ∑ i, v i with hT
  have h : ∀ j, ‖v j‖ ^ 2 - ‖T - v j‖ ^ 2 =
      2 * (T.re * (v j).re + T.im * (v j).im) - ‖T‖ ^ 2 := by
    intro j
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  simp_rw [h]
  have hre : ∑ j, (v j).re = T.re := by rw [hT, Complex.re_sum]
  have him : ∑ j, (v j).im = T.im := by rw [hT, Complex.im_sum]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hre, him, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

lemma ofReal_max0 (x : ℝ) : ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

lemma ennreal_identity {N : ℕ} (x : Fin N → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : ∑ j, x j = -c) :
    ∑ j, ENNReal.ofReal (x j) + ENNReal.ofReal c = ∑ j, ENNReal.ofReal (-x j) := by
  have key : ∑ j, max (x j) 0 + c = ∑ j, max (-x j) 0 := by
    have : ∀ j, x j = max (x j) 0 - max (-x j) 0 := fun j => (max_zero_sub_eq_self (x j)).symm
    have h2 : ∑ j, x j = ∑ j, max (x j) 0 - ∑ j, max (-x j) 0 := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun j _ => this j)
    linarith
  have := congrArg ENNReal.ofReal key
  rw [ENNReal.ofReal_add (Finset.sum_nonneg (fun j _ => le_max_right _ _)) hc,
    ENNReal.ofReal_sum_of_nonneg (fun j _ => le_max_right _ _),
    ENNReal.ofReal_sum_of_nonneg (fun j _ => le_max_right _ _)] at this
  simpa only [ofReal_max0] using this

def rotf {n : ℕ} (j : Fin (n + 1)) (θ : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ := fun k => θ (j + k)

def qf {n : ℕ} (a : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : Fin (n + 1) → ℝ := fun k => a (j + k)

noncomputable def Gf {n : ℕ} (q : Fin (n + 1) → ℝ) (θ : Fin (n + 1) → ℝ) : ℝ :=
  (q 0 ^ 2 - ‖S (Fin.tail q) (Fin.tail θ)‖ ^ 2) / ‖S q θ‖ ^ 2

noncomputable def Af {n : ℕ} (a : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ENNReal :=
  P n {ψ | ‖S (Fin.tail (qf a j)) ψ‖ < a j}

noncomputable def Bf {n : ℕ} (a : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ENNReal :=
  P n {ψ | a j < ‖S (Fin.tail (qf a j)) ψ‖}

lemma qf_zero {n : ℕ} (a : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : qf a j 0 = a j := by
  simp [qf]

lemma meas_Gf {n : ℕ} (q : Fin (n + 1) → ℝ) : Measurable fun θ => ENNReal.ofReal (Gf q θ) :=
  meas_G (fun θ => q 0 ^ 2 - ‖S (Fin.tail q) (Fin.tail θ)‖ ^ 2) (fun θ => ‖S q θ‖ ^ 2)
    (continuous_const.sub (((continuous_S _).comp continuous_tail).norm.pow 2))
    ((continuous_S q).norm.pow 2)

lemma neg_Gf {n : ℕ} (q : Fin (n + 1) → ℝ) (θ : Fin (n + 1) → ℝ) :
    -Gf q θ = (‖S (Fin.tail q) (Fin.tail θ)‖ ^ 2 - q 0 ^ 2) / ‖S q θ‖ ^ 2 := by
  rw [Gf, ← neg_div, neg_sub]

lemma meas_Gf' {n : ℕ} (q : Fin (n + 1) → ℝ) : Measurable fun θ => ENNReal.ofReal (-Gf q θ) := by
  simp only [neg_Gf]
  exact meas_G (fun θ => ‖S (Fin.tail q) (Fin.tail θ)‖ ^ 2 - q 0 ^ 2) (fun θ => ‖S q θ‖ ^ 2)
    ((((continuous_S _).comp continuous_tail).norm.pow 2).sub continuous_const)
    ((continuous_S q).norm.pow 2)

lemma int_A {n : ℕ} (a : Fin (n + 1) → ℝ) (ha : ∀ i, 0 < a i) (j : Fin (n + 1)) :
    ∫⁻ θ, ENNReal.ofReal (Gf (qf a j) (rotf j θ)) ∂(P (n + 1)) = Af a j := by
  rw [show (∫⁻ θ, ENNReal.ofReal (Gf (qf a j) (rotf j θ)) ∂(P (n + 1))) =
      ∫⁻ θ, ENNReal.ofReal (Gf (qf a j) θ) ∂(P (n + 1)) from
    (rot_mp j).lintegral_comp (meas_Gf (qf a j))]
  rw [Af, ← qf_zero a j]
  exact cons_lt (qf a j) (by rw [qf_zero]; exact ha j)

lemma int_B {n : ℕ} (a : Fin (n + 1) → ℝ) (ha : ∀ i, 0 < a i) (j : Fin (n + 1)) :
    ∫⁻ θ, ENNReal.ofReal (-Gf (qf a j) (rotf j θ)) ∂(P (n + 1)) = Bf a j := by
  rw [show (∫⁻ θ, ENNReal.ofReal (-Gf (qf a j) (rotf j θ)) ∂(P (n + 1))) =
      ∫⁻ θ, ENNReal.ofReal (-Gf (qf a j) θ) ∂(P (n + 1)) from
    (rot_mp j).lintegral_comp (meas_Gf' (qf a j))]
  rw [Bf, ← qf_zero a j]
  simp only [neg_Gf]
  exact cons_gt (qf a j) (by rw [qf_zero]; exact ha j)

lemma S_rot {n : ℕ} (a : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (θ : Fin (n + 1) → ℝ) :
    S (qf a j) (rotf j θ) = S a θ :=
  Fintype.sum_equiv (Equiv.addLeft j) _ _ (fun k => rfl)

lemma S_tail_rot {n : ℕ} (a : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (θ : Fin (n + 1) → ℝ) :
    S (Fin.tail (qf a j)) (Fin.tail (rotf j θ)) = S a θ - a j * e (θ j) := by
  have h2 : S (qf a j) (rotf j θ) =
      (qf a j 0 : ℂ) * e (rotf j θ 0) + S (Fin.tail (qf a j)) (Fin.tail (rotf j θ)) :=
    Fin.sum_univ_succ (fun k => (qf a j k : ℂ) * e (rotf j θ k))
  rw [S_rot, qf_zero] at h2
  have h3 : rotf j θ 0 = θ j := by simp [rotf]
  rw [h3] at h2
  linear_combination -h2

lemma pointwise {m : ℕ} (a : Fin (m + 3) → ℝ) (ha : ∀ i, 0 < a i) (θ : Fin (m + 3) → ℝ)
    (hθ : S a θ ≠ 0) :
    ∑ j, ENNReal.ofReal (Gf (qf a j) (rotf j θ)) + ENNReal.ofReal ((m : ℝ) + 1) =
      ∑ j, ENNReal.ofReal (-Gf (qf a j) (rotf j θ)) := by
  apply ennreal_identity _ _ (by positivity)
  have hG : ∀ j, Gf (qf a j) (rotf j θ) = (a j ^ 2 - ‖S a θ - a j * e (θ j)‖ ^ 2) / ‖S a θ‖ ^ 2 := by
    intro j; rw [Gf, S_tail_rot, S_rot, qf_zero]
  simp only [hG]
  rw [← Finset.sum_div]
  have hv : ∀ j, ‖(a j : ℂ) * e (θ j)‖ = a j := by
    intro j; rw [norm_mul, norm_e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ha j), mul_one]
  have hid := sum_identity (fun j => (a j : ℂ) * e (θ j))
  simp only [hv] at hid
  have hSdef : (∑ i, (a i : ℂ) * e (θ i)) = S a θ := rfl
  rw [hSdef] at hid
  rw [hid]
  have hn : ‖S a θ‖ ^ 2 ≠ 0 := by have := norm_pos_iff.2 hθ; positivity
  field_simp
  push_cast
  ring

lemma main_ge2 (m : ℕ) (a : Fin (m + 3) → ℝ) (ha : ∀ i, 0 < a i) :
    ∑ j : Fin (m + 3), W (a j) (fun i : Fin (m + 2) => a (j + i.succ)) = 1 := by
  have hae : ∀ᵐ θ ∂(P (m + 3)), S a θ ≠ 0 := by
    rw [ae_iff]; simpa using Z_zero a ha
  have hint : ∫⁻ θ, (∑ j, ENNReal.ofReal (Gf (qf a j) (rotf j θ)) + ENNReal.ofReal ((m : ℝ) + 1))
      ∂(P (m + 3)) = ∫⁻ θ, ∑ j, ENNReal.ofReal (-Gf (qf a j) (rotf j θ)) ∂(P (m + 3)) :=
    lintegral_congr_ae (hae.mono fun θ hθ => pointwise a ha θ hθ)
  have hmA : ∀ j ∈ (Finset.univ : Finset (Fin (m + 3))),
      Measurable (fun θ => ENNReal.ofReal (Gf (qf a j) (rotf j θ))) :=
    fun j _ => (meas_Gf (qf a j)).comp (rot_mp j).measurable
  have hmB : ∀ j ∈ (Finset.univ : Finset (Fin (m + 3))),
      Measurable (fun θ => ENNReal.ofReal (-Gf (qf a j) (rotf j θ))) :=
    fun j _ => (meas_Gf' (qf a j)).comp (rot_mp j).measurable
  rw [lintegral_add_right _ measurable_const, lintegral_finset_sum Finset.univ hmA,
    lintegral_finset_sum Finset.univ hmB, lintegral_const, measure_univ, mul_one] at hint
  simp only [int_A a ha, int_B a ha] at hint
  have hAB : ∀ j, Af a j + Bf a j = 1 := by
    intro j
    have hZ : P (m + 2) {ψ | ‖S (Fin.tail (qf a j)) ψ‖ = a j} = 0 :=
      Z_norm (Fin.tail (qf a j)) (fun i => ha _) (a j)
    have hm2 : MeasurableSet {ψ | a j < ‖S (Fin.tail (qf a j)) ψ‖} :=
      measurableSet_lt measurable_const (continuous_S _).norm.measurable
    have hm3 : MeasurableSet {ψ | ‖S (Fin.tail (qf a j)) ψ‖ = a j} :=
      measurableSet_eq_fun (continuous_S _).norm.measurable measurable_const
    have hdisj : Disjoint {ψ | ‖S (Fin.tail (qf a j)) ψ‖ < a j}
        {ψ | a j < ‖S (Fin.tail (qf a j)) ψ‖} :=
      Set.disjoint_left.2 (fun ψ (h1 : ‖S (Fin.tail (qf a j)) ψ‖ < a j)
        (h2 : a j < ‖S (Fin.tail (qf a j)) ψ‖) => lt_asymm h1 h2)
    have hunion : {ψ | ‖S (Fin.tail (qf a j)) ψ‖ < a j} ∪ {ψ | a j < ‖S (Fin.tail (qf a j)) ψ‖} =
        {ψ | ‖S (Fin.tail (qf a j)) ψ‖ = a j}ᶜ := by
      ext ψ
      simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_compl_iff]
      constructor
      · rintro (h | h)
        · exact h.ne
        · exact h.ne'
      · intro h; exact lt_or_gt_of_ne h
    rw [Af, Bf, ← measure_union hdisj hm2, hunion, measure_compl hm3 (measure_ne_top _ _), hZ,
      measure_univ, tsub_zero]
  have hfinA : ∀ j, Af a j ≠ ⊤ := fun j => measure_ne_top _ _
  have hfinB : ∀ j, Bf a j ≠ ⊤ := fun j => measure_ne_top _ _
  have hBA : ∀ j, (Bf a j).toReal = 1 - (Af a j).toReal := by
    intro j
    have := congrArg ENNReal.toReal (hAB j)
    rw [ENNReal.toReal_add (hfinA j) (hfinB j), ENNReal.toReal_one] at this
    linarith
  have hreal := congrArg ENNReal.toReal hint
  rw [ENNReal.toReal_add (ENNReal.sum_ne_top.2 (fun j _ => hfinA j)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_sum (fun j _ => hfinA j), ENNReal.toReal_sum (fun j _ => hfinB j),
    ENNReal.toReal_ofReal (by positivity)] at hreal
  simp only [hBA, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hreal
  have hW : ∀ j, W (a j) (fun i : Fin (m + 2) => a (j + i.succ)) = (Af a j).toReal := fun j => rfl
  simp only [hW]
  push_cast at hreal
  linarith

lemma W_zero (b : ℝ) (hb : 0 < b) (c : Fin 0 → ℝ) : W b c = 1 := by
  unfold W; simp [hb]

lemma W_one (b : ℝ) (c : Fin 1 → ℝ) (hc : 0 < c 0) : W b c = if c 0 < b then 1 else 0 := by
  unfold W
  have : ∀ t : Fin 1 → ℝ, ‖∑ i, (c i : ℂ) * exp (2 * Real.pi * t i * I)‖ = c 0 := by
    intro t
    rw [Fin.sum_univ_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    rw [show ‖exp (2 * (Real.pi : ℂ) * (t 0 : ℂ) * I)‖ = 1 from norm_e (t 0), mul_one]
  simp only [this]
  split_ifs with h <;> simp [h]

theorem solution_aux : type_of% @OMA.S_mo_392723.main := by
  intro n a ha
  rcases n with _ | _ | m
  · rw [Fin.sum_univ_one, W_zero _ (ha 0)]
    simp
  · rw [Fin.sum_univ_two, W_one _ _ (ha _), W_one _ _ (ha _)]
    have e1 : ((0 : Fin 2) + (0 : Fin 1).succ) = 1 := by decide
    have e2 : ((1 : Fin 2) + (0 : Fin 1).succ) = 0 := by decide
    simp only [e1, e2]
    rcases lt_trichotomy (a 0) (a 1) with h | h | h
    · simp [h, not_lt.2 h.le, h.ne]
    · simp [h]
    · simp [h, not_lt.2 h.le, h.ne']
  · rw [main_ge2 m a ha]
    simp

end OMA.MO392723

theorem OMA.solution : type_of% @OMA.S_mo_392723.main := OMA.MO392723.solution_aux
