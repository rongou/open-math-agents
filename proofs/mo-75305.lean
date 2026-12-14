import OMAStatements.S_mo_75305

open MeasureTheory Set Real Filter
open scoped ENNReal

namespace OMA.Mo75305

private noncomputable abbrev positiveVolume : Measure ℝ := volume.restrict (Ioi 0)

private lemma integrable_of_nonzero_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (h : (∫ x, f x ∂μ) ≠ 0) : Integrable f μ := by
  by_contra hn
  exact h (integral_undef hn)

private noncomputable def exponential : Measure ℝ :=
  positiveVolume.withDensity (fun y => ENNReal.ofReal (exp (-y)))

private noncomputable def normalizedPower (s y : ℝ) : ℝ := y ^ s / Gamma (1 + s)

private lemma gammaIntegral {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    Integrable (fun t : ℝ => t ^ (s - 1) * exp (-(r * t))) positiveVolume := by
  apply integrable_of_nonzero_integral
  change (∫ t : ℝ in Ioi 0, t ^ (s - 1) * exp (-(r * t))) ≠ 0
  rw [integral_rpow_mul_exp_neg_mul_Ioi hs hr]
  positivity

private lemma gammaLIntegral {s r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    ∫⁻ t, ENNReal.ofReal (t ^ (s - 1) * exp (-(r * t))) ∂positiveVolume =
      ENNReal.ofReal ((1 / r) ^ s * Gamma s) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (gammaIntegral hs hr)]
  · exact congrArg ENNReal.ofReal (integral_rpow_mul_exp_neg_mul_Ioi hs hr)
  · filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioi] with t ht
    exact mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le

private instance exponential_probability : IsProbabilityMeasure exponential := by
  constructor
  rw [exponential, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simpa using gammaLIntegral (s := 1) (r := 1) zero_lt_one zero_lt_one

private theorem exponential_pos : ∀ᵐ y ∂exponential, 0 < y := by
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (self_mem_ae_restrict (μ := volume) measurableSet_Ioi)

private instance exponential_noAtoms : NullSingletonClass exponential := by
  constructor
  intro y
  exact (withDensity_absolutelyContinuous _ _) (measure_singleton y : positiveVolume {y} = 0)

private lemma normalized_pos {s y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    0 < normalizedPower s y :=
  div_pos (rpow_pos_of_pos hy _) (Gamma_pos_of_pos (by linarith))

private lemma normalized_integrable_mean {s : ℝ} (hs : 0 < s) :
    Integrable (normalizedPower s) exponential ∧
      (∫ y, normalizedPower s y ∂exponential) = 1 := by
  have hG : 0 < Gamma (1 + s) := Gamma_pos_of_pos (by linarith)
  have hm : Measurable (normalizedPower s) := by unfold normalizedPower; fun_prop
  have hnonneg : 0 ≤ᵐ[exponential] normalizedPower s := by
    filter_upwards [exponential_pos] with y hy using (normalized_pos hs hy).le
  have hlin : (∫⁻ y, ENNReal.ofReal (normalizedPower s y) ∂exponential) = 1 := by
    rw [exponential, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hm.ennreal_ofReal]
    calc
      _ = ∫⁻ y, ENNReal.ofReal (Gamma (1 + s))⁻¹ *
          ENNReal.ofReal (y ^ (1 + s - 1) * exp (-(1 * y))) ∂positiveVolume := by
        apply lintegral_congr_ae
        filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioi] with y hy
        simp only [Pi.mul_apply]
        rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hG.le)]
        congr 1
        rw [show 1 + s - 1 = s by ring, one_mul, normalizedPower, div_eq_mul_inv]
        ring
      _ = 1 := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          gammaLIntegral (show 0 < 1 + s by linarith) zero_lt_one]
        simp only [one_div, inv_one, one_rpow, one_mul, ENNReal.ofReal_inv_of_pos hG]
        exact ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top
  have hInt : Integrable (normalizedPower s) exponential := by
    refine (integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal.aemeasurable
      (hlin.trans_ne ENNReal.one_ne_top)).congr ?_
    filter_upwards [hnonneg] with y hy using ENNReal.toReal_ofReal hy
  exact ⟨hInt, by
    rw [← ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg),
      ofReal_integral_eq_lintegral_ofReal hInt hnonneg, hlin, ENNReal.toReal_one]⟩

private lemma integral_strict {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hlt : ∀ᵐ x ∂μ, f x < g x) : (∫ x, f x ∂μ) < ∫ x, g x ∂μ := by
  have hpos : 0 < ∫ x, g x - f x ∂μ := by
    refine (integral_pos_iff_support_of_nonneg_ae
      (hlt.mono fun _ h => (sub_pos.mpr h).le) (hg.sub hf)).2 ?_
    have hs : Function.support (fun x => g x - f x) =ᵐ[μ] (univ : Set X) := by
      filter_upwards [hlt] with x hx
      apply propext
      change x ∈ Function.support (fun y => g y - f y) ↔ x ∈ univ
      simp [Function.mem_support, (sub_pos.mpr hx).ne']
    rw [measure_congr hs, measure_univ]
    exact zero_lt_one
  rw [integral_sub hg hf] at hpos
  linarith

private noncomputable def sectionValue (β D z : ℝ) : ℝ := (D + z ^ (1 / β)) ^ β

private noncomputable def sectionSlope (β D z : ℝ) : ℝ :=
  (1 + D / z ^ (1 / β)) ^ (β - 1)

private lemma section_deriv {β D z : ℝ} (hβ : 1 < β) (hD : 0 < D) (hz : 0 < z) :
    HasDerivAt (sectionValue β D) (sectionSlope β D z) z := by
  have ha : 0 < 1 / β := by positivity
  have hx : 0 < z ^ (1 / β) := rpow_pos_of_pos hz _
  have hbase : 0 < D + z ^ (1 / β) := add_pos hD hx
  have h := (Real.hasDerivAt_rpow_const (p := β) (x := D + z ^ (1 / β))
      (Or.inl hbase.ne')).comp z
    ((Real.hasDerivAt_rpow_const (p := 1 / β) (x := z) (Or.inl hz.ne')).const_add D)
  change HasDerivAt (sectionValue β D) _ z at h
  convert h using 1
  unfold sectionSlope
  rw [show 1 + D / z ^ (1 / β) = (D + z ^ (1 / β)) / z ^ (1 / β) by
      field_simp; ring,
    div_rpow hbase.le hx.le, ← rpow_mul hz.le]
  rw [show (1 / β) * (β - 1) = -(1 / β - 1) by field_simp; ring,
    rpow_neg hz.le, div_inv_eq_mul]
  field_simp

private lemma section_deriv_anti {β D : ℝ} (hβ : 1 < β) (hD : 0 < D) :
    StrictAntiOn (sectionSlope β D) (Ioi 0) := by
  intro u hu v hv huv
  have hu' : 0 < u := hu
  have huP : 0 < u ^ (1 / β) := rpow_pos_of_pos hu' _
  have huvP : u ^ (1 / β) < v ^ (1 / β) :=
    rpow_lt_rpow hu'.le huv (by positivity)
  have hv' : 0 < v := hv
  exact rpow_lt_rpow (by positivity)
    (add_lt_add_right (div_lt_div_of_pos_left hD huP huvP) 1) (by linarith)

private lemma section_secant {β D l r : ℝ} (hβ : 1 < β) (hD : 0 < D)
    (hl : 0 < l) (hlr : l < r) :
    ∃ c ∈ Ioo l r, sectionValue β D r - sectionValue β D l =
      sectionSlope β D c * (r - l) := by
  have hder (z : ℝ) (hz : z ∈ Icc l r) := section_deriv hβ hD (hl.trans_le hz.1)
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope (sectionValue β D)
    (sectionSlope β D) hlr
    (fun z hz => (hder z hz).continuousAt.continuousWithinAt)
    (fun z hz => hder z ⟨hz.1.le, hz.2.le⟩)
  exact ⟨c, hc, (eq_div_iff (sub_ne_zero.mpr hlr.ne')).mp he |>.symm⟩

-- Compare the normalized powers at their crossing. The secant slope on either
-- side gives a strict bound by the same linear correction, which has mean zero.
private lemma section_integral_strict {β D p q : ℝ} (hβ : 1 < β) (hD : 0 < D)
    (hp : 0 < p) (hpq : p < q)
    (hIp : Integrable (fun y => sectionValue β D (normalizedPower p y)) exponential)
    (hIq : Integrable (fun y => sectionValue β D (normalizedPower q y)) exponential) :
    (∫ y, sectionValue β D (normalizedPower q y) ∂exponential) <
      ∫ y, sectionValue β D (normalizedPower p y) ∂exponential := by
  have hq := hp.trans hpq
  have hGp : 0 < Gamma (1 + p) := Gamma_pos_of_pos (by linarith)
  have hGq : 0 < Gamma (1 + q) := Gamma_pos_of_pos (by linarith)
  let t := (Gamma (1 + q) / Gamma (1 + p)) ^ (q - p)⁻¹
  have ht : 0 < t := rpow_pos_of_pos (div_pos hGq hGp) _
  have htPow : t ^ (q - p) = Gamma (1 + q) / Gamma (1 + p) :=
    rpow_inv_rpow (div_pos hGq hGp).le (sub_pos.mpr hpq).ne'
  have hratio (y : ℝ) (hy : 0 < y) :
      normalizedPower q y = normalizedPower p y *
        (y ^ (q - p) / t ^ (q - p)) := by
    have hpow : y ^ p * y ^ (q - p) = y ^ q := by
      rw [← rpow_add hy, show p + (q - p) = q by ring]
    unfold normalizedPower
    rw [htPow, mul_div, div_mul_eq_mul_div, hpow]
    field_simp
  have hmono (s : ℝ) (hs : 0 < s) : StrictMonoOn (normalizedPower s) (Ioi 0) := by
    intro u hu v hv huv
    exact div_lt_div_of_pos_right (rpow_lt_rpow (show 0 < u from hu).le huv hs)
      (Gamma_pos_of_pos (by linarith))
  let m := sectionSlope β D (normalizedPower p t)
  let fp := fun y => sectionValue β D (normalizedPower p y)
  let fq := fun y => sectionValue β D (normalizedPower q y)
  let corr := fun y => m * (normalizedPower q y - normalizedPower p y)
  have hpoint : ∀ᵐ y ∂exponential, fq y - fp y < corr y := by
    have hne : ∀ᵐ y ∂exponential, y ≠ t := by
      rw [ae_iff]
      simp
    filter_upwards [exponential_pos, hne] with y hy hyt
    have hzp := normalized_pos hp hy
    have hzq := normalized_pos hq hy
    rcases lt_or_gt_of_ne hyt with hylt | hygt
    · have hqp : normalizedPower q y < normalizedPower p y := by
        rw [hratio y hy, mul_lt_iff_lt_one_right hzp,
          div_lt_one (rpow_pos_of_pos ht _)]
        exact rpow_lt_rpow hy.le hylt (sub_pos.mpr hpq)
      obtain ⟨c, hc, he⟩ := section_secant hβ hD hzq hqp
      have hcm : m < sectionSlope β D c := section_deriv_anti hβ hD
        (hzq.trans hc.1) (normalized_pos hp ht) (hc.2.trans (hmono p hp hy ht hylt))
      have hm := mul_lt_mul_of_pos_right hcm (sub_pos.mpr hqp)
      change sectionValue β D (normalizedPower q y) -
        sectionValue β D (normalizedPower p y) < m * _
      linarith only [he, hm, mul_sub m (normalizedPower q y) (normalizedPower p y),
        mul_sub m (normalizedPower p y) (normalizedPower q y)]
    · have hpq' : normalizedPower p y < normalizedPower q y := by
        rw [hratio y hy, lt_mul_iff_one_lt_right hzp,
          one_lt_div (rpow_pos_of_pos ht _)]
        exact rpow_lt_rpow ht.le hygt (sub_pos.mpr hpq)
      obtain ⟨c, hc, he⟩ := section_secant hβ hD hzp hpq'
      have hcm : sectionSlope β D c < m := section_deriv_anti hβ hD
        (normalized_pos hp ht) (hzp.trans hc.1) ((hmono p hp ht hy hygt).trans hc.1)
      simpa only [fp, fq, corr, he] using mul_lt_mul_of_pos_right hcm (sub_pos.mpr hpq')
  have hpM := normalized_integrable_mean hp
  have hqM := normalized_integrable_mean hq
  have hcI : Integrable corr exponential := (hqM.1.sub hpM.1).const_mul m
  have hh := integral_strict (hIq.sub hIp) hcI hpoint
  change (∫ y, fq y - fp y ∂exponential) < ∫ y, corr y ∂exponential at hh
  rw [integral_sub hIq hIp] at hh
  have hcZ : (∫ y, corr y ∂exponential) = 0 := by
    simp only [corr, integral_const_mul, integral_sub hqM.1 hpM.1, hqM.2, hpM.2,
      sub_self, mul_zero]
  rw [hcZ] at hh
  exact sub_neg.mp hh

private def orthant (n : ℕ) : Set (Fin n → ℝ) := univ.pi (fun _ => Ioi 0)

private lemma orthant_measurable (n : ℕ) : MeasurableSet (orthant n) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioi)

private lemma domain_measurable (n : ℕ) (β : ℝ) : MeasurableSet (S_mo_75305.A n β) := by
  have h : S_mo_75305.A n β =
      orthant n ∩ {x | 1 < ∑ i, x i ^ (1 / β)} := by
    ext x
    simp [S_mo_75305.A, orthant]
  rw [h]
  exact (orthant_measurable n).inter
    (measurableSet_lt (f := fun _ => (1 : ℝ))
      (g := fun x : Fin n → ℝ => ∑ i, x i ^ (1 / β)) measurable_const (by fun_prop))

private noncomputable def coordinatePower {n : ℕ} (α u : ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ := fun i => u * x i ^ α

private noncomputable def cutoff {n : ℕ} (β s : ℝ) (y : Fin n → ℝ) : ℝ :=
  (∑ i, y i ^ (s / β)) ^ (β / s)

private lemma cutoff_measurable (n : ℕ) (β s : ℝ) :
    Measurable (@cutoff n β s) := by unfold cutoff; fun_prop

private lemma cutoff_positive {n : ℕ} [Nonempty (Fin n)] {β s : ℝ}
    {y : Fin n → ℝ} (hy : y ∈ orthant n) : 0 < cutoff β s y := by
  unfold cutoff
  exact rpow_pos_of_pos (Finset.sum_pos (fun i _ => rpow_pos_of_pos (hy i (mem_univ i)) _)
    Finset.univ_nonempty) _

private lemma coordinatePower_image {n : ℕ} [Nonempty (Fin n)] {α β u : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hu : 0 < u) :
    coordinatePower α u '' S_mo_75305.A n β =
      orthant n ∩ {y | u < cutoff β α⁻¹ y} := by
  have hs : 0 < α⁻¹ := inv_pos.mpr hα
  have he : α * (α⁻¹ / β) = 1 / β := by field_simp
  have hcut (x : Fin n → ℝ) (hx : x ∈ orthant n) :
      u < cutoff β α⁻¹ (coordinatePower α u x) ↔ 1 < ∑ i, x i ^ (1 / β) := by
    have hsum : 0 < ∑ i, (coordinatePower α u x i) ^ (α⁻¹ / β) :=
      Finset.sum_pos (fun i _ => rpow_pos_of_pos
        (mul_pos hu (rpow_pos_of_pos (hx i (mem_univ i)) _)) _) Finset.univ_nonempty
    have hsumEq : (∑ i, coordinatePower α u x i ^ (α⁻¹ / β)) =
        u ^ (α⁻¹ / β) * ∑ i, x i ^ (1 / β) := by
      rw [Finset.mul_sum]
      congr 1
      ext i
      rw [coordinatePower, mul_rpow hu.le (rpow_nonneg (hx i (mem_univ i)).le _),
        ← rpow_mul (hx i (mem_univ i)).le, he]
    have hapo : 0 < α⁻¹ / β := div_pos hs hβ
    have hr : (cutoff β α⁻¹ (coordinatePower α u x)) ^ (α⁻¹ / β) =
        ∑ i, coordinatePower α u x i ^ (α⁻¹ / β) := by
      rw [cutoff, ← rpow_mul hsum.le,
        show (β / α⁻¹) * (α⁻¹ / β) = 1 by field_simp, rpow_one]
    have hpos : 0 < cutoff β α⁻¹ (coordinatePower α u x) :=
      cutoff_positive (fun i _ => mul_pos hu (rpow_pos_of_pos (hx i (mem_univ i)) _))
    rw [← rpow_lt_rpow_iff hu.le hpos.le hapo,
      hr, hsumEq, lt_mul_iff_one_lt_right (rpow_pos_of_pos hu _)]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨fun i _ => mul_pos hu (rpow_pos_of_pos (hx.1 i) _), (hcut x (fun i _ => hx.1 i)).2 hx.2⟩
  · rintro ⟨hy, hbound⟩
    let x : Fin n → ℝ := fun i => (y i / u) ^ α⁻¹
    have hx : x ∈ orthant n := fun i _ => rpow_pos_of_pos (div_pos (hy i (mem_univ i)) hu) _
    have heq : coordinatePower α u x = y := by
      ext i
      change u * ((y i / u) ^ α⁻¹) ^ α = y i
      rw [rpow_inv_rpow (div_nonneg (hy i (mem_univ i)).le hu.le) hα.ne']
      field_simp
    exact ⟨x, ⟨fun i => hx i (mem_univ i), (hcut x hx).1 (heq ▸ hbound)⟩, heq⟩

private noncomputable def diagonalDerivative {n : ℕ} (d : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi (fun i => d i • ContinuousLinearMap.proj i)

private lemma diagonalDerivative_det {n : ℕ} (d : Fin n → ℝ) :
    (diagonalDerivative d).det = ∏ i, d i := by
  classical
  have h : (diagonalDerivative d).toLinearMap = Matrix.toLin' (Matrix.diagonal d) := by
    rw [Matrix.diagonal_toLin', diagonalDerivative, ContinuousLinearMap.coe_pi]
    rfl
  rw [ContinuousLinearMap.det, h, LinearMap.det_toLin', Matrix.det_diagonal]

private lemma coordinatePower_deriv {n : ℕ} {α u : ℝ} {x : Fin n → ℝ}
    (hx : x ∈ orthant n) :
    HasFDerivAt (coordinatePower α u)
      (diagonalDerivative (fun i => (u * α) * x i ^ (α - 1))) x := by
  apply hasFDerivAt_pi.mpr
  intro i
  have hh := (Real.hasDerivAt_rpow_const (p := α) (x := x i)
    (Or.inl (hx i (mem_univ i)).ne')).const_mul u
  have hi := hh.comp_hasFDerivAt x
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
  change HasFDerivAt (fun x : Fin n → ℝ => u * x i ^ α) _ x at hi
  rw [← mul_assoc] at hi
  exact hi

private lemma coordinatePower_injective {n : ℕ} {α u : ℝ} (hα : 0 < α) (hu : 0 < u)
    (β : ℝ) : InjOn (@coordinatePower n α u) (S_mo_75305.A n β) := by
  intro x hx y hy heq
  ext i
  have he : u * x i ^ α = u * y i ^ α := congrFun heq i
  have hi := mul_left_cancel₀ hu.ne' he
  apply_fun (fun z : ℝ => z ^ α⁻¹) at hi
  simpa only [← rpow_mul (hx.1 i).le, ← rpow_mul (hy.1 i).le, mul_inv_cancel₀ hα.ne',
    rpow_one] using hi

private noncomputable def jacPower {n : ℕ} (α : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ i, x i ^ (α - 1)

private noncomputable def coefficient (n : ℕ) (α : ℝ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 + α * i)

private lemma coefficient_positive (n : ℕ) {α : ℝ} (hα : 0 < α) :
    0 < coefficient n α := by
  unfold coefficient
  exact Finset.prod_pos (fun i _ => by positivity)

private lemma coefficient_gamma (n : ℕ) {α : ℝ} (hα : 0 < α) :
    coefficient n α * Gamma α⁻¹ = α ^ n * Gamma (α⁻¹ + n) := by
  induction n with
  | zero => simp [coefficient]
  | succ n ih =>
    rw [coefficient, Finset.prod_range_succ, ← coefficient,
      mul_right_comm, ih, Nat.cast_succ, ← add_assoc,
      Gamma_add_one (show α⁻¹ + n ≠ 0 by positivity), pow_succ]
    have hh : 1 + α * n = α * (α⁻¹ + n) := by field_simp
    rw [hh]
    ring

private lemma cutoff_lintegral {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    ∫⁻ u in Ioo 0 b, ENNReal.ofReal (u ^ (s - 1)) = ENNReal.ofReal (b ^ s / s) := by
  have h := integral_rpow (a := 0) (b := b) (r := s - 1)
    (Or.inl (by linarith))
  rw [show s - 1 + 1 = s by ring, zero_rpow hs.ne', sub_zero] at h
  rw [intervalIntegral.integral_of_le hb.le] at h
  have hI : IntegrableOn (fun u : ℝ => u ^ (s - 1)) (Ioc 0 b) := by
    apply integrable_of_nonzero_integral
    rw [h]
    positivity
  have hset : Ioo (0 : ℝ) b =ᵐ[(volume : Measure ℝ)] Ioc 0 b :=
    Ioo_ae_eq_Ioc
  rw [setLIntegral_congr hset, ← ofReal_integral_eq_lintegral_ofReal hI, h]
  filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioc] with u hu
  exact rpow_nonneg hu.1.le _

-- At fixed auxiliary scale, the diagonal Jacobian cancels the power product
-- in the original integrand.
private lemma fixed_scale {n : ℕ} [Nonempty (Fin n)] {α β u : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hu : 0 < u) :
    (∫⁻ x in S_mo_75305.A n β,
      ENNReal.ofReal (u ^ (α⁻¹ + n - 1) * exp (-(u * ∑ i, x i ^ α)) * jacPower α x)) =
    ∫⁻ y in orthant n ∩ {y | u < cutoff β α⁻¹ y},
      ENNReal.ofReal (u ^ (α⁻¹ - 1) / α ^ n * exp (-∑ i, y i)) := by
  rw [← coordinatePower_image hα hβ hu,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (domain_measurable n β)
      (fun x hx => (coordinatePower_deriv (u := u) (α := α) (fun i _ => hx.1 i)).hasFDerivWithinAt)
      (coordinatePower_injective hα hu β)]
  refine setLIntegral_congr_fun (domain_measurable n β) fun x hx => ?_
  rw [diagonalDerivative_det, ← ENNReal.ofReal_mul (abs_nonneg _)]
  have hj : 0 < jacPower α x := Finset.prod_pos (fun i _ => rpow_pos_of_pos (hx.1 i) _)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    show (∏ i, x i ^ (α - 1)) = jacPower α x by rfl,
    abs_of_pos (mul_pos (pow_pos (mul_pos hu hα) _) hj)]
  congr 1
  have hsum : (∑ i, coordinatePower α u x i) = u * ∑ i, x i ^ α := by
    simp only [coordinatePower, Finset.mul_sum]
  rw [hsum, mul_pow, show α⁻¹ + (n : ℝ) - 1 = (n : ℝ) + (α⁻¹ - 1) by ring,
    rpow_add hu, rpow_natCast]
  field_simp

private noncomputable abbrev exponentialProduct (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => exponential)

private lemma exponentialProduct_pos (n : ℕ) : ∀ᵐ y ∂exponentialProduct n, ∀ i, 0 < y i := by
  exact ae_all_iff.2 fun i =>
    (measurePreserving_eval (fun _ : Fin n => exponential) i).quasiMeasurePreserving.ae exponential_pos

private lemma exponentialProduct_density (n : ℕ) :
    exponentialProduct n = ((volume : Measure (Fin n → ℝ)).restrict (orthant n)).withDensity
      (fun y => ENNReal.ofReal (exp (- ∑ i, y i))) := by
  classical
  have hbase : (volume : Measure (Fin n → ℝ)).restrict (orthant n) =
      Measure.pi (fun _ : Fin n => positiveVolume) := by
    rw [volume_pi]
    exact Measure.restrict_pi_pi (fun _ : Fin n => (volume : Measure ℝ)) (fun _ => Ioi 0)
  rw [hbase]
  unfold exponentialProduct
  apply Measure.pi_eq
  intro S hS
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS), Measure.restrict_pi_pi]
  let w : ℝ → ℝ := fun t => exp (-t)
  have hw : Integrable w positiveVolume := by
    simpa [w] using gammaIntegral (s := 1) (r := 1) zero_lt_one zero_lt_one
  have hW := Integrable.fintype_prod (μ := fun i => positiveVolume.restrict (S i))
    (f := fun _ => w) (fun _ => hw.restrict)
  have hnn (x : Fin n → ℝ) : 0 ≤ ∏ i, w (x i) :=
    Finset.prod_nonneg (fun _ _ => (exp_pos _).le)
  simp_rw [← Finset.sum_neg_distrib, Real.exp_sum]
  change (∫⁻ y, ENNReal.ofReal (∏ i, w (y i))
    ∂Measure.pi (fun i => positiveVolume.restrict (S i))) = ∏ i, exponential (S i)
  rw [← ofReal_integral_eq_lintegral_ofReal hW (Eventually.of_forall hnn),
    integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro i _
    rw [ofReal_integral_eq_lintegral_ofReal hw.restrict
      (Eventually.of_forall fun t => (exp_pos (-t)).le)]
    exact (withDensity_apply _ (hS i)).symm
  · intro i _
    exact integral_nonneg (fun t => (exp_pos (-t)).le)

private noncomputable def aggregate {n : ℕ} (β : ℝ) (s : Fin n → ℝ) (y : Fin n → ℝ) : ℝ :=
  (∑ i, normalizedPower (s i) (y i) ^ (1 / β)) ^ β

private lemma aggregate_measurable {n : ℕ} (β : ℝ) (s : Fin n → ℝ) :
    Measurable (aggregate β s) := by unfold aggregate normalizedPower; fun_prop

private lemma aggregate_integrable {n : ℕ} {β : ℝ} (hβ : 0 < β) {s : Fin n → ℝ}
    (hs : ∀ i, 0 < s i) : Integrable (aggregate β s) (exponentialProduct n) := by
  let z := fun y : Fin n → ℝ => ∑ i, normalizedPower (s i) (y i)
  have hz : Integrable z (exponentialProduct n) :=
    integrable_finsetSum _ fun i _ => by
      have hm := measurePreserving_eval (fun _ : Fin n => exponential) i
      change Integrable (normalizedPower (s i) ∘ Function.eval i) (exponentialProduct n)
      apply Integrable.comp_measurable _ hm.measurable
      rw [hm.map_eq]
      exact (normalized_integrable_mean (hs i)).1
  refine (hz.const_mul ((n : ℝ) ^ β)).mono' (aggregate_measurable β s).aestronglyMeasurable ?_
  filter_upwards [exponentialProduct_pos n] with y hy
  have hnonnull (i : Fin n) := (normalized_pos (hs i) (hy i)).le
  have hz0 : 0 ≤ z y := Finset.sum_nonneg (fun i _ => hnonnull i)
  have hsum : (∑ i, normalizedPower (s i) (y i) ^ (1 / β)) ≤ (n : ℝ) * z y ^ (1 / β) := by
    calc
      _ ≤ ∑ _ : Fin n, z y ^ (1 / β) := by
        apply Finset.sum_le_sum
        intro i hi
        exact rpow_le_rpow (hnonnull i) (Finset.single_le_sum (fun j _ => hnonnull j) hi)
          (by positivity)
      _ = _ := by simp
  have hagg : 0 ≤ aggregate β s y := rpow_nonneg
    (Finset.sum_nonneg (fun i _ => rpow_nonneg (hnonnull i) _)) _
  rw [Real.norm_eq_abs, abs_of_nonneg hagg]
  calc
    _ ≤ ((n : ℝ) * z y ^ (1 / β)) ^ β :=
      rpow_le_rpow (Finset.sum_nonneg (fun i _ => rpow_nonneg (hnonnull i) _)) hsum hβ.le
    _ = _ := by
      rw [mul_rpow (by positivity) (rpow_nonneg hz0 _), ← rpow_mul hz0,
        show 1 / β * β = 1 by field_simp, rpow_one]

private noncomputable def expectation {n : ℕ} (β : ℝ) (s : Fin n → ℝ) : ℝ :=
  ∫ y, aggregate β s y ∂exponentialProduct n

-- Split off the coordinate being replaced and integrate its strict comparison
-- over all choices of the remaining coordinates.
private lemma expectation_compare {n : ℕ} (hn : 0 < n) {β p q : ℝ} (hβ : 1 < β)
    (hp : 0 < p) (hpq : p < q) (s : Fin (n + 1) → ℝ) (hs : ∀ i, 0 < s i)
    (i : Fin (n + 1)) :
    expectation β (Function.update s i q) < expectation β (Function.update s i p) := by
  have hβ0 : 0 < β := by linarith
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => exponential) i).symm
  let f := fun r => aggregate β (Function.update s i r) ∘ e
  have hcomp (r : ℝ) (hr : 0 < r) :
      Integrable (f r) (exponential.prod (exponentialProduct n)) := by
    apply (he.integrable_comp_emb e.measurableEmbedding).2
    apply aggregate_integrable hβ0
    intro j
    by_cases h : j = i
    · subst j; simpa using hr
    · simpa [Function.update_of_ne h] using hs j
  have hIp := hcomp p hp
  have hIq := hcomp q (hp.trans hpq)
  have hsplit (r : ℝ) (t : ℝ) (y : Fin n → ℝ) :
      f r (t, y) = sectionValue β
        (∑ j : Fin n, normalizedPower (s (i.succAbove j)) (y j) ^ (1 / β))
        (normalizedPower r t) := by
    simp only [f, aggregate, sectionValue, Function.comp_apply]
    rw [Fin.sum_univ_succAbove _ i]
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, add_comm,
      Fin.succAbove_ne]
  unfold expectation
  rw [← he.integral_comp', ← he.integral_comp']
  change (∫ z, f q z ∂exponential.prod (exponentialProduct n)) <
    ∫ z, f p z ∂exponential.prod (exponentialProduct n)
  rw [integral_prod_symm _ hIq, integral_prod_symm _ hIp]
  apply integral_strict hIq.integral_prod_right hIp.integral_prod_right
  filter_upwards [exponentialProduct_pos n, hIp.prod_left_ae, hIq.prod_left_ae] with y hy hpy hqy
  simp_rw [hsplit] at hpy hqy ⊢
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact section_integral_strict hβ
    (Finset.sum_pos (fun j _ => rpow_pos_of_pos (normalized_pos (hs _) (hy j)) _)
      Finset.univ_nonempty) hp hpq hpy hqy

private lemma expectation_strict {n : ℕ} (hn : 0 < n) {β p q : ℝ} (hβ : 1 < β)
    (hp : 0 < p) (hpq : p < q) :
    expectation (n := n + 1) β (fun _ => q) < expectation (n := n + 1) β (fun _ => p) := by
  classical
  let param := fun (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) => if i ∈ S then q else p
  have hstep (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) (hi : i ∉ S) :
      expectation β (param (insert i S)) < expectation β (param S) := by
    have hpos (j : Fin (n + 1)) : 0 < param S j := by
      unfold param
      split <;> linarith
    have hq : Function.update (param S) i q = param (insert i S) := by
      funext j
      by_cases h : j = i <;> simp [param, h, Function.update]
    have hp' : Function.update (param S) i p = param S := by
      funext j
      by_cases h : j = i <;> simp [param, h, hi, Function.update]
    simpa only [hq, hp'] using expectation_compare hn hβ hp hpq (param S) hpos i
  have hweak (S : Finset (Fin (n + 1))) :
      expectation β (param S) ≤ expectation β (param ∅) := by
    induction S using Finset.induction_on with
    | empty => rfl
    | insert i S hi ih => exact (hstep S i hi).le.trans ih
  have hne : (Finset.univ : Finset (Fin (n + 1))).Nonempty := Finset.univ_nonempty
  obtain ⟨i, hi⟩ := hne
  have h := (hstep (Finset.univ.erase i) i (by simp)).trans_le (hweak (Finset.univ.erase i))
  rw [Finset.insert_erase hi] at h
  simpa [param] using h

-- Introduce an auxiliary Gamma integral, apply Tonelli twice, and integrate
-- the auxiliary coordinate up to the transformed domain cutoff.
private lemma domain_lintegral {n : ℕ} [Nonempty (Fin n)] {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    (∫⁻ x in S_mo_75305.A n β, ENNReal.ofReal (S_mo_75305.g n α x)) =
    ∫⁻ y, ENNReal.ofReal (aggregate β (fun _ : Fin n => α⁻¹) y) ∂exponentialProduct n := by
  let s := α⁻¹
  have hs : 0 < s := inv_pos.mpr hα
  have hsn : 0 < s + n := by positivity
  have hG : 0 < Gamma (s + n) := Gamma_pos_of_pos hsn
  have hGs : 0 < Gamma s := Gamma_pos_of_pos hs
  have hC : 0 < coefficient n α := coefficient_positive n hα
  have hA := domain_measurable n β
  have hO := orthant_measurable n
  let K := coefficient n α / Gamma (s + n)
  have hK : 0 < K := div_pos hC hG
  let F := fun (x : Fin n → ℝ) (u : ℝ) =>
    ENNReal.ofReal (u ^ (s + n - 1) * exp (-(u * ∑ i, x i ^ α)) * jacPower α x)
  let H := fun (u : ℝ) (y : Fin n → ℝ) =>
    ({y | u < cutoff β s y} : Set (Fin n → ℝ)).indicator
      (fun y => ENNReal.ofReal (u ^ (s - 1) / α ^ n * exp (-∑ i, y i))) y
  have hF : Measurable (Function.uncurry F) := by unfold F Function.uncurry jacPower; fun_prop
  have hH : Measurable (Function.uncurry H) := by
    change Measurable (fun z : ℝ × (Fin n → ℝ) =>
      ({y | z.1 < cutoff β s y} : Set (Fin n → ℝ)).indicator
        (fun y => ENNReal.ofReal (z.1 ^ (s - 1) / α ^ n * exp (-∑ i, y i))) z.2)
    have hh : MeasurableSet {z : ℝ × (Fin n → ℝ) | z.1 < cutoff β s z.2} :=
      measurableSet_lt measurable_fst ((cutoff_measurable n β s).comp measurable_snd)
    exact Measurable.indicator (by fun_prop) hh
  have hpoint (x : Fin n → ℝ) (hx : x ∈ S_mo_75305.A n β) :
      ENNReal.ofReal (S_mo_75305.g n α x) =
        ENNReal.ofReal K * ∫⁻ u, F x u ∂positiveVolume := by
    have hj : 0 < jacPower α x := Finset.prod_pos (fun i _ => rpow_pos_of_pos (hx.1 i) _)
    have hv : 0 < ∑ i, x i ^ α :=
      Finset.sum_pos (fun i _ => rpow_pos_of_pos (hx.1 i) _) Finset.univ_nonempty
    have hprod : (∏ i, x i) ^ (α - 1) = jacPower α x :=
      (Real.finsetProd_rpow Finset.univ x (fun i _ => (hx.1 i).le) _).symm
    have hpow : (1 / (∑ i, x i ^ α)) ^ (s + n) = (∑ i, x i ^ α) ^ (-1 / α - n) := by
      rw [one_div, inv_rpow hv.le, ← rpow_neg hv.le]
      congr 1
      dsimp [s]
      ring
    simp_rw [F, ENNReal.ofReal_mul' hj.le]
    have hg := gammaLIntegral hsn hv
    simp_rw [mul_comm (∑ i, x i ^ α) _] at hg
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hg, hpow,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hK.le]
    simp only [S_mo_75305.g, hprod, K, coefficient]
    congr 1
    field_simp
  have hinner (u : ℝ) (hu : 0 < u) :
      (∫⁻ x in S_mo_75305.A n β, F x u) = ∫⁻ y in orthant n, H u y := by
    have hB : MeasurableSet {y : Fin n → ℝ | u < cutoff β s y} :=
      measurableSet_lt measurable_const (cutoff_measurable n β s)
    change _ = ∫⁻ y in orthant n, Set.indicator _ _ y
    rw [lintegral_indicator hB, Measure.restrict_restrict hB, inter_comm]
    exact fixed_scale hα hβ hu
  have hinner' (y : Fin n → ℝ) (hy : y ∈ orthant n) :
      (∫⁻ u, H u y ∂positiveVolume) =
        ENNReal.ofReal (cutoff β s y ^ s / s / α ^ n * exp (-∑ i, y i)) := by
    change (∫⁻ u, (Iio (cutoff β s y)).indicator
      (fun u => ENNReal.ofReal (u ^ (s - 1) / α ^ n * exp (-∑ i, y i))) u
      ∂positiveVolume) = _
    rw [lintegral_indicator measurableSet_Iio, positiveVolume,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi]
    have hnonneg : 0 ≤ (α ^ n)⁻¹ * exp (-∑ i, y i) := by positivity
    have heq (u : ℝ) : u ^ (s - 1) / α ^ n * exp (-∑ i, y i) =
        u ^ (s - 1) * ((α ^ n)⁻¹ * exp (-∑ i, y i)) := by ring
    simp_rw [heq, ENNReal.ofReal_mul' hnonneg]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, cutoff_lintegral hs (cutoff_positive hy),
      ← ENNReal.ofReal_mul' hnonneg]
    congr 1
    ring
  have hnormalize (y : Fin n → ℝ) (hy : y ∈ orthant n) :
      K * (cutoff β s y ^ s / s / α ^ n * exp (-∑ i, y i)) =
        exp (-∑ i, y i) * aggregate β (fun _ => s) y := by
    let B := ∑ i, y i ^ (s / β)
    have hB : 0 < B :=
      Finset.sum_pos (fun i _ => rpow_pos_of_pos (hy i (mem_univ i)) _) Finset.univ_nonempty
    have hG1 : 0 < Gamma (1 + s) := Gamma_pos_of_pos (by linarith)
    have hcut : cutoff β s y ^ s = B ^ β := by
      change (B ^ (β / s)) ^ s = B ^ β
      rw [← rpow_mul hB.le, div_mul_cancel₀ _ hs.ne']
    have hagg : aggregate β (fun _ => s) y = B ^ β / Gamma (1 + s) := by
      have heq (i : Fin n) : normalizedPower s (y i) ^ (1 / β) =
          y i ^ (s / β) / Gamma (1 + s) ^ (1 / β) := by
        rw [normalizedPower, div_rpow (rpow_nonneg (hy i (mem_univ i)).le _) hG1.le,
          ← rpow_mul (hy i (mem_univ i)).le, div_eq_mul_one_div s β]
      unfold aggregate
      simp_rw [heq]
      rw [← Finset.sum_div, div_rpow hB.le (rpow_nonneg hG1.le _),
        ← rpow_mul hG1.le, show 1 / β * β = 1 by field_simp, rpow_one]
    have hc := coefficient_gamma n hα
    change coefficient n α * Gamma s = α ^ n * Gamma (s + n) at hc
    have hKG : K = α ^ n / Gamma s := by
      dsimp [K]
      apply (div_eq_div_iff hG.ne' hGs.ne').2 hc
    rw [hcut, hagg, hKG, add_comm 1 s, Gamma_add_one hs.ne']
    field_simp
  calc
    _ = ∫⁻ x in S_mo_75305.A n β, ENNReal.ofReal K * ∫⁻ u, F x u ∂positiveVolume :=
      setLIntegral_congr_fun hA hpoint
    _ = ENNReal.ofReal K * ∫⁻ u, (∫⁻ x in S_mo_75305.A n β, F x u) ∂positiveVolume := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hF.aemeasurable]
    _ = ENNReal.ofReal K * ∫⁻ u, (∫⁻ y in orthant n, H u y) ∂positiveVolume := by
      congr 1
      apply lintegral_congr_ae
      filter_upwards [self_mem_ae_restrict (μ := volume) measurableSet_Ioi] with u hu
      exact hinner u hu
    _ = ENNReal.ofReal K * ∫⁻ y in orthant n, ∫⁻ u, H u y ∂positiveVolume := by
      rw [lintegral_lintegral_swap hH.aemeasurable]
    _ = ∫⁻ y in orthant n,
        ENNReal.ofReal (exp (-∑ i, y i)) * ENNReal.ofReal (aggregate β (fun _ => s) y) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun hO fun y hy => ?_
      rw [hinner' y hy, ← ENNReal.ofReal_mul hK.le, ← ENNReal.ofReal_mul (exp_pos _).le,
        hnormalize y hy]
    _ = _ := by
      rw [exponentialProduct_density, lintegral_withDensity_eq_lintegral_mul _
        (by fun_prop) (aggregate_measurable β _).ennreal_ofReal]
      rfl

private lemma expectation_eq {n : ℕ} [Nonempty (Fin n)] {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    S_mo_75305.I n β α = expectation β (fun _ : Fin n => α⁻¹) := by
  have hA := domain_measurable n β
  have hleft : 0 ≤ᵐ[(volume : Measure (Fin n → ℝ)).restrict (S_mo_75305.A n β)]
      S_mo_75305.g n α := by
    filter_upwards [self_mem_ae_restrict (μ := volume) hA] with x hx
    have hp : 0 < ∏ i, x i := Finset.prod_pos (fun i _ => hx.1 i)
    have hv : 0 < ∑ i, x i ^ α :=
      Finset.sum_pos (fun i _ => rpow_pos_of_pos (hx.1 i) _) Finset.univ_nonempty
    exact mul_nonneg (mul_nonneg (coefficient_positive n hα).le (rpow_nonneg hv.le _))
      (rpow_nonneg hp.le _)
  have hright : 0 ≤ᵐ[exponentialProduct n] aggregate β (fun _ => α⁻¹) := by
    filter_upwards [exponentialProduct_pos n] with y hy
    exact rpow_nonneg
      (Finset.sum_nonneg (fun i _ => rpow_nonneg (normalized_pos (inv_pos.mpr hα) (hy i)).le _)) _
  have hRi := aggregate_integrable hβ (s := fun _ : Fin n => α⁻¹) (fun _ => inv_pos.mpr hα)
  have hI := domain_lintegral (n := n) hα hβ
  rw [← ofReal_integral_eq_lintegral_ofReal hRi hright] at hI
  have hMeas : Measurable (S_mo_75305.g n α) := by
    unfold S_mo_75305.g
    fun_prop
  have hLi : IntegrableOn (S_mo_75305.g n α) (S_mo_75305.A n β) := by
    exact ⟨hMeas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hleft).2 (hI.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hLi hleft] at hI
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hleft) (integral_nonneg_of_ae hright)).1 hI

end OMA.Mo75305

theorem OMA.solution : type_of% @OMA.S_mo_75305.main := by
  intro n hn β hβ a ha b hb hab
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  cases n with
  | zero => omega
  | succ n =>
    have hn0 : 0 < n := by omega
    change OMA.S_mo_75305.I (n + 1) β a < OMA.S_mo_75305.I (n + 1) β b
    rw [OMA.Mo75305.expectation_eq ha0 (by linarith),
      OMA.Mo75305.expectation_eq hb0 (by linarith)]
    apply OMA.Mo75305.expectation_strict hn0 hβ (inv_pos.mpr hb0)
    simpa only [one_div] using one_div_lt_one_div_of_lt ha0 hab
