import OMAStatements.S_mo_444467
import Mathlib

open Set Real MeasureTheory Filter
open scoped ENNReal NNReal FourierTransform Topology BigOperators
namespace PowerExponentialOrder

private abbrev UnitInterval := Icc (0 : ℝ) 1

private noncomputable def sibuyaWeight (d : ℝ) (n : ℕ) : ℝ :=
  -(Ring.choose d (n + 1) * (-1 : ℝ) ^ (n + 1))

private lemma sibuyaWeight_nonneg {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) (n : ℕ) :
    0 ≤ sibuyaWeight d n := by
  rw [sibuyaWeight, Ring.choose_eq_smul, smul_eq_mul,
    Polynomial.descPochhammer_smeval_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_cast,
    Polynomial.ascPochhammer_smeval_eq_eval]
  rw [← descPochhammer_eval_eq_ascPochhammer, descPochhammer_eval_eq_prod_range, Finset.prod_range_succ']
  simp only [Nat.cast_zero, sub_zero, pow_succ, mul_neg_one]
  rw [show -((↑(n + 1).factorial : ℝ)⁻¹ * ((∏ i ∈ Finset.range n, (d - ↑(i + 1))) * d) *
        -(-1 : ℝ) ^ n) =
      (↑(n + 1).factorial : ℝ)⁻¹ * d *
        ((∏ i ∈ Finset.range n, (d - ↑(i + 1))) * (-1 : ℝ) ^ n) by ring]
  refine mul_nonneg (by positivity) ?_
  have hh : (∏ _i ∈ Finset.range n, (-1 : ℝ)) = (-1 : ℝ) ^ n := by simp
  rw [← hh, ← Finset.prod_mul_distrib]
  refine Finset.prod_nonneg fun i _ => ?_
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

private lemma sibuya_series (d : ℝ) {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) :
    HasSum (fun n => sibuyaWeight d n * z ^ (n + 1)) (1 - (1 - z) ^ d) := by
  have hzball : -z ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq]
    simpa [abs_of_nonneg hz, sub_zero] using
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hz'
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := d)).hasSum hzball
  have h' : HasSum (fun n => Ring.choose d n * (-z) ^ n) ((1 - z) ^ d) := by
    have he : (fun n => (binomialSeries ℝ d n) (fun _ => -z)) =
        (fun n => Ring.choose d n * (-z) ^ n) := by
      funext n
      rw [binomialSeries_apply]
      simp [List.prod_ofFn, Finset.prod_const, smul_eq_mul]
    simpa only [he, zero_add, sub_eq_add_neg] using h
  have hs : HasSum (fun n => Ring.choose d (n + 1) * (-z) ^ (n + 1))
      ((1 - z) ^ d - 1) := by
    simpa using (hasSum_nat_add_iff' (f := fun n => Ring.choose d n * (-z) ^ n) 1).2 h'
  have he : (fun n => sibuyaWeight d n * z ^ (n + 1)) =
      -(fun n => Ring.choose d (n + 1) * (-z) ^ (n + 1)) := by
    funext n
    simp only [sibuyaWeight, Pi.neg_apply, neg_mul, mul_assoc, ← mul_pow, neg_one_mul, one_mul]
  rw [he, ← neg_sub]
  exact hs.neg

private lemma sibuya_sum {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) :
    HasSum (sibuyaWeight d) 1 := by
  have hn := sibuyaWeight_nonneg hd.le hd'
  have hb : ∀ s : Finset ℕ, ∑ n ∈ s, sibuyaWeight d n ≤ 1 := by
    intro s
    have hc : ContinuousAt (fun z : ℝ => ∑ n ∈ s, sibuyaWeight d n * z ^ (n + 1)) 1 :=
      (by fun_prop : Continuous (fun z : ℝ => ∑ n ∈ s, sibuyaWeight d n * z ^ (n + 1))).continuousAt
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    have hh : ∑ n ∈ s, sibuyaWeight d n * (1 : ℝ) ^ (n + 1) ≤ 1 := by
      refine le_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
        (Ioi_mem_nhds zero_lt_one)] with z hz hz₀
      have hz' : z < 1 := hz
      have hs := sibuya_series d hz₀.le hz'
      calc
        _ ≤ 1 - (1 - z) ^ d := by
          rw [← hs.tsum_eq]
          exact hs.summable.sum_le_tsum s (fun n _ => mul_nonneg (hn n) (pow_nonneg hz₀.le _))
        _ ≤ 1 := by have := Real.rpow_nonneg (sub_nonneg.mpr hz'.le) d; linarith
    simpa using hh
  have hs := summable_of_sum_le (fun n => hn n) hb
  convert hs.hasSum using 1
  symm
  apply le_antisymm (hs.tsum_le_of_sum_le hb)
  ·
    have ht : Tendsto (fun z : ℝ => 1 - (1 - z) ^ d) (𝓝[<] 1) (𝓝 1) := by
      have hg : Tendsto (fun z : ℝ => 1 - z) (𝓝[<] 1) (𝓝 0) := by
        have hh : ContinuousWithinAt (fun z : ℝ => 1 - z) (Iio 1) 1 :=
          (by fun_prop : Continuous (fun z : ℝ => 1 - z)).continuousWithinAt
        simpa using hh.tendsto
      have h := (continuousAt_rpow_const 0 d (Or.inr hd.le)).tendsto.comp hg
      simpa [Function.comp_def, Real.zero_rpow hd.ne'] using tendsto_const_nhds.sub h
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin, (nhdsWithin_le_nhds (s := Iio (1 : ℝ))) (Ioi_mem_nhds zero_lt_one)] with z hz hz₀
    have hz' : z < 1 := hz
    have hs' := sibuya_series d (le_of_lt hz₀) hz'
    rw [← hs'.tsum_eq]
    exact hs'.summable.tsum_le_tsum (fun n => by
      calc
        _ ≤ sibuyaWeight d n * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (le_of_lt hz₀) hz'.le) (hn n)
        _ = _ := mul_one _) hs

private abbrev Positive := Ioi (0 : ℝ)

private def unitOne : UnitInterval := ⟨1, by simp⟩

private def unitMul (z : UnitInterval × UnitInterval) : UnitInterval :=
  ⟨(z.1 : ℝ) * (z.2 : ℝ), mul_nonneg z.1.2.1 z.2.2.1,
    mul_le_one₀ z.1.2.2 z.2.2.1 z.2.2.2⟩

private lemma unitMul_measurable : Measurable unitMul := by
  apply Measurable.subtype_mk
  fun_prop

private noncomputable def powerLaw (μ : Measure UnitInterval) : ℕ → Measure UnitInterval
  | 0 => Measure.dirac unitOne
  | n + 1 => ((powerLaw μ n).prod μ).map unitMul

private lemma powerLaw_prob (μ : Measure UnitInterval) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (powerLaw μ n) := by
  induction n with
  | zero => unfold powerLaw; infer_instance
  | succ n ih =>
    letI := ih
    unfold powerLaw
    exact Measure.isProbabilityMeasure_map unitMul_measurable.aemeasurable

private lemma powerLaw_moment (μ : Measure UnitInterval) [IsProbabilityMeasure μ]
    (t : ℝ) (n : ℕ) :
    (∫ z : UnitInterval, (z : ℝ) ^ t ∂powerLaw μ n) =
      (∫ z : UnitInterval, (z : ℝ) ^ t ∂μ) ^ n := by
  have hm : Measurable (fun z : UnitInterval => (z : ℝ) ^ t) := by fun_prop
  induction n with
  | zero => simp [powerLaw, unitOne]
  | succ n ih =>
    letI := powerLaw_prob μ n
    rw [powerLaw, integral_map unitMul_measurable.aemeasurable hm.aestronglyMeasurable]
    change (∫ z : UnitInterval × UnitInterval, ((z.1 : ℝ) * (z.2 : ℝ)) ^ t
      ∂(powerLaw μ n).prod μ) = _
    have hh (z : UnitInterval × UnitInterval) :
        ((z.1 : ℝ) * (z.2 : ℝ)) ^ t = (z.1 : ℝ) ^ t * (z.2 : ℝ) ^ t :=
      Real.mul_rpow z.1.2.1 z.2.2.1
    simp_rw [hh]
    rw [integral_prod_mul (fun z : UnitInterval => (z : ℝ) ^ t)
      (fun z : UnitInterval => (z : ℝ) ^ t), ih, pow_succ]

private noncomputable def sibuyaPoint (c : ℝ) (hc : 0 ≤ c) (n : ℕ) : UnitInterval :=
  ⟨exp (-c * (n + 1 : ℕ)), (exp_pos _).le,
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (by positivity))⟩

private noncomputable def sibuyaLaw (d c : ℝ) (hc : 0 ≤ c) : Measure UnitInterval :=
  Measure.sum fun n => ENNReal.ofReal (sibuyaWeight d n) • Measure.dirac (sibuyaPoint c hc n)

private lemma sibuyaLaw_prob {d c : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hc : 0 ≤ c) :
    IsProbabilityMeasure (sibuyaLaw d c hc) :=
  (sibuya_sum hd hd').isProbabilityMeasure_sum_dirac (sibuyaWeight_nonneg hd.le hd')

private lemma sibuyaLaw_moment {d c t : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (hc : 0 < c) (ht : 0 < t) :
    (∫ z : UnitInterval, (z : ℝ) ^ t ∂sibuyaLaw d c hc.le) =
      1 - (1 - exp (-(t * c))) ^ d := by
  rw [sibuyaLaw, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  have h := sibuya_series d (exp_pos (-(t * c))).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos ht hc)))
  rw [← h.tsum_eq]
  congr with n
  rw [ENNReal.toReal_ofReal (sibuyaWeight_nonneg hd.le hd' n), smul_eq_mul, sibuyaPoint,
    ← Real.exp_mul, ← Real.exp_nat_mul]
  push_cast
  congr 2
  ring

private lemma stable_approximation {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    Tendsto (fun n : ℕ => (1 - (1 - exp (-(t * ((n : ℝ) ^ (-(1 / d)))))) ^ d) ^ n)
      atTop (𝓝 (exp (-(t ^ d)))) := by
  let c : ℕ → ℝ := fun n => (n : ℝ) ^ (-(1 / d))
  let u : ℕ → ℝ := fun n => t * c n
  have hc : Tendsto c atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (one_div_pos.mpr hd)).comp tendsto_natCast_atTop_atTop
  have hu₀ : Tendsto u atTop (𝓝 0) := by
    simpa [u] using hc.const_mul t
  have he : ∀ᶠ n in atTop, 0 < u n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact mul_pos ht (rpow_pos_of_pos (by exact_mod_cast (Nat.zero_lt_of_lt hn)) _)
  have hu : Tendsto u atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu₀, he⟩
  have hs : Tendsto (fun x : ℝ => (1 - exp (-x)) / x) (𝓝[>] 0) (𝓝 1) := by
    have h : HasDerivAt (fun x : ℝ => 1 - exp (-x)) 1 0 := by
      simpa using (((hasDerivAt_exp (- (0 : ℝ))).comp 0
        (hasDerivAt_id (0 : ℝ)).neg).const_sub 1)
    simpa [Function.comp_def, div_eq_inv_mul] using h.tendsto_slope_zero_right
  have hratio : Tendsto (fun n => ((1 - exp (-u n)) / u n) ^ d) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuousAt_rpow_const 1 d (Or.inr hd.le)).tendsto.comp (hs.comp hu)
  have hprod : Tendsto (fun n : ℕ => (n : ℝ) * (-(1 - exp (-u n)) ^ d)) atTop (𝓝 (-(t ^ d))) := by
    have hh : Tendsto (fun n => -(t ^ d) * ((1 - exp (-u n)) / u n) ^ d)
        atTop (𝓝 (-(t ^ d))) := by simpa using hratio.const_mul (-(t ^ d))
    apply hh.congr' 
    filter_upwards [eventually_ge_atTop 1, he] with n hn hu'
    have hn' : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn)
    have he' : 0 ≤ 1 - exp (-u n) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
    have huu : (u n) ^ d = t ^ d * (n : ℝ)⁻¹ := by
      dsimp [u, c]
      rw [Real.mul_rpow ht.le (Real.rpow_nonneg hn'.le _), ← Real.rpow_mul hn'.le,
        show -(1 / d) * d = -1 by field_simp, rpow_neg_one]
    rw [Real.div_rpow he' hu'.le, huu]
    have ht' : t ^ d ≠ 0 := (rpow_pos_of_pos ht _).ne'
    field_simp
  simpa [u, c, sub_eq_add_neg] using Real.tendsto_one_add_pow_exp_of_tendsto hprod

private lemma stable_compact {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ μ : ProbabilityMeasure UnitInterval, ∀ t : ℝ, 0 < t →
      (∫ z : UnitInterval, (z : ℝ) ^ t ∂(μ : Measure UnitInterval)) = exp (-(t ^ d)) := by
  let c : ℕ → ℝ := fun n => (n : ℝ) ^ (-(1 / d))
  have hc (n : ℕ) : 0 ≤ c n := Real.rpow_nonneg (Nat.cast_nonneg n) _
  let laws (n : ℕ) : ProbabilityMeasure UnitInterval :=
    haveI := sibuyaLaw_prob hd hd' (hc n)
    ⟨powerLaw (sibuyaLaw d (c n) (hc n)) n, powerLaw_prob _ n⟩
  obtain ⟨μ, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq laws
  refine ⟨μ, fun t ht => ?_⟩
  let f : BoundedContinuousFunction UnitInterval ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun z => (z : ℝ) ^ t, (Real.continuous_rpow_const ht.le).comp continuous_subtype_val⟩
  apply tendsto_nhds_unique ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) f)
  refine ((stable_approximation hd ht).comp hφ.tendsto_atTop).congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (1 : ℕ))] with n hn
  have hc' : 0 < c (φ n) := rpow_pos_of_pos (by exact_mod_cast Nat.zero_lt_of_lt hn) _
  change _ = ∫ z : UnitInterval, (z : ℝ) ^ t ∂powerLaw (sibuyaLaw d (c (φ n)) _) (φ n)
  letI := sibuyaLaw_prob hd hd' (hc (φ n))
  rw [powerLaw_moment, sibuyaLaw_moment hd hd' hc' ht]
  rfl

private lemma stable_positive {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) :
    ∃ μ : Measure Positive, IsProbabilityMeasure μ ∧ ∀ t : ℝ, 0 ≤ t →
      (∫ z : Positive, exp (-t * (z : ℝ)) ∂μ) = exp (-(t ^ d)) := by
  obtain ⟨limitLaw, hl⟩ := stable_compact hd hd'
  let μ : Measure UnitInterval := limitLaw
  let s : Set UnitInterval := {z | 0 < (z : ℝ)}
  let r : Set UnitInterval := {z | (z : ℝ) = 1}
  have hsm : MeasurableSet s := measurable_subtype_coe measurableSet_Ioi
  have hrm : MeasurableSet r := measurable_subtype_coe (measurableSet_singleton 1)
  have hm (t : ℝ) : Measurable (fun z : UnitInterval => (z : ℝ) ^ t) := by fun_prop
  have hi (t : ℝ) (ht : 0 < t) : Integrable (fun z : UnitInterval => (z : ℝ) ^ t) μ :=
    (integrable_const (1 : ℝ)).mono' (hm t).aestronglyMeasurable
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (rpow_nonneg z.2.1 _)]
        exact rpow_le_one z.2.1 z.2.2 ht.le)
  have hle (t : ℝ) (ht : 0 < t) : exp (-(t ^ d)) ≤ μ.real s := by
    rw [← hl t ht, ← integral_indicator_one hsm]
    refine integral_mono (hi t ht) ((integrable_const _).indicator hsm) fun z => ?_
    by_cases hz : z ∈ s
    · rw [indicator_of_mem hz]
      exact rpow_le_one z.2.1 z.2.2 ht.le
    · have hz₀ : (z : ℝ) = 0 := le_antisymm (le_of_not_gt hz) z.2.1
      rw [indicator_of_notMem hz, hz₀, zero_rpow ht.ne']
  have hge (t : ℝ) (ht : 0 < t) : μ.real r ≤ exp (-(t ^ d)) := by
    rw [← hl t ht, ← integral_indicator_one hrm]
    refine integral_mono ((integrable_const _).indicator hrm) (hi t ht) fun z => ?_
    by_cases hz : z ∈ r
    · rw [indicator_of_mem hz, show (z : ℝ) = 1 from hz, one_rpow]
      exact le_rfl
    · rw [indicator_of_notMem hz]
      exact rpow_nonneg z.2.1 _
  have hs₁ : 1 ≤ μ.real s := by
    have h : Tendsto (fun t : ℝ => exp (-(t ^ d))) (𝓝[>] 0) (𝓝 1) := by
      have hh : ContinuousAt (fun t : ℝ => exp (-(t ^ d))) 0 :=
        continuous_exp.continuousAt.comp (continuousAt_rpow_const 0 d (Or.inr hd.le)).neg
      simpa [zero_rpow hd.ne'] using hh.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    apply le_of_tendsto h
    exact eventually_nhdsWithin_of_forall (fun t ht => hle t ht)
  have hr₀ : μ.real r ≤ 0 := by
    apply ge_of_tendsto (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_rpow_atTop hd)))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact hge t (zero_lt_one.trans_le ht)
  have hs : ∀ᵐ z : UnitInterval ∂μ, 0 < (z : ℝ) := by
    apply (mem_ae_iff_prob_eq_one hsm).2
    apply le_antisymm (prob_le_one)
    exact (ENNReal.toReal_le_toReal (by simp) (measure_ne_top _ _)).1
      (by simpa [measureReal_def] using hs₁)
  have hr : ∀ᵐ z : UnitInterval ∂μ, (z : ℝ) ≠ 1 := by
    simp only [ae_iff, not_not]
    change μ r = 0
    have hzero : (μ r).toReal = 0 := le_antisymm hr₀ ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ r), hzero, ENNReal.ofReal_zero]
  let g (z : UnitInterval) : Positive :=
    ⟨if h : 0 < (z : ℝ) ∧ (z : ℝ) < 1 then -log (z : ℝ) else 1,
      by split_ifs with h; exacts [neg_pos.mpr (log_neg h.1 h.2), (show (0 : ℝ) < 1 from zero_lt_one)]⟩
  have hg : Measurable g := by
    apply Measurable.subtype_mk
    apply Measurable.ite (MeasurableSet.inter hsm (measurable_subtype_coe measurableSet_Iio))
      (measurable_log.comp measurable_subtype_coe).neg measurable_const
  refine ⟨μ.map g, Measure.isProbabilityMeasure_map hg.aemeasurable, ?_⟩
  intro t ht
  rcases ht.eq_or_lt with rfl | ht
  · haveI := Measure.isProbabilityMeasure_map (μ := μ) hg.aemeasurable
    simp [zero_rpow hd.ne']
  rw [integral_map hg.aemeasurable (by fun_prop), ← hl t ht]
  apply integral_congr_ae
  filter_upwards [hs, hr] with z hz hz'
  have h : 0 < (z : ℝ) ∧ (z : ℝ) < 1 := ⟨hz, lt_of_le_of_ne z.2.2 hz'⟩
  rw [show (g z : ℝ) = -log (z : ℝ) by simp [g, h]]
  rw [Real.rpow_def_of_pos hz]
  congr 1
  ring

open OMA.S_mo_444467 (density transform)

private lemma even_integral {f : ℝ → ℝ} (hf : Function.Even f)
    (hi : IntegrableOn f (Ioi (0 : ℝ))) :
    Integrable f ∧ (∫ x, f x) = 2 * ∫ x in Ioi (0 : ℝ), f x := by
  have hn : IntegrableOn f (Iic (0 : ℝ)) := by
    have he : (fun x => f (-x)) = f := funext hf
    have hi' : IntegrableOn f (Ici (0 : ℝ)) := (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hi
    have hn' : IntegrableOn f (Ici (-(0 : ℝ))) := by simpa only [neg_zero] using hi'
    have hh := hn'.comp_neg_Iic (c := 0)
    rwa [he] at hh
  have h : Integrable f := by
    have hu := hi.union hn
    rwa [show Ioi (0 : ℝ) ∪ Iic 0 = univ by ext; simp, integrableOn_univ] at hu
  refine ⟨h, ?_⟩
  rw [← integral_add_compl measurableSet_Ioi h, compl_Ioi]
  have he : (∫ x in Ioi (0 : ℝ), f x) = ∫ x in Iic (0 : ℝ), f x := by
    have he' : (fun x : ℝ => f (-x)) = f := funext hf
    simpa only [he', neg_zero] using (integral_comp_neg_Ioi 0 f)
  rw [← he, two_mul]

private noncomputable def precision (a : ℝ) : ℝ :=
  (Gamma (1 / a) / Gamma (3 / a)) ^ (-(a / 2))

private noncomputable def amplitude (a : ℝ) : ℝ :=
  a / 2 * (sqrt (Gamma (3 / a)) / Gamma (1 / a) ^ (3 / 2 : ℝ))

private lemma precision_pos {a : ℝ} (ha : 0 < a) : 0 < precision a := by
  unfold precision
  exact rpow_pos_of_pos (div_pos (Gamma_pos_of_pos (by positivity))
    (Gamma_pos_of_pos (by positivity))) _

private lemma amplitude_pos {a : ℝ} (ha : 0 < a) : 0 < amplitude a := by
  have h₁ := Gamma_pos_of_pos (show 0 < 1 / a by positivity)
  have h₃ := Gamma_pos_of_pos (show 0 < 3 / a by positivity)
  unfold amplitude
  positivity

private lemma density_eq_kernel {a : ℝ} (ha : 0 < a) (x : ℝ) :
    density a x = amplitude a * exp (-precision a * |x| ^ a) := by
  have h := div_pos (Gamma_pos_of_pos (show 0 < 1 / a by positivity))
    (Gamma_pos_of_pos (show 0 < 3 / a by positivity))
  unfold density amplitude precision
  dsimp only
  rw [Real.rpow_neg h.le]
  congr 2
  ring

private lemma density_measurable {a : ℝ} (ha : 0 < a) : Measurable (density a) := by
  have he : density a = fun x => amplitude a * exp (-precision a * |x| ^ a) :=
    funext (density_eq_kernel ha)
  rw [he]
  fun_prop

private lemma density_pos {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 < density a x := by
  rw [density_eq_kernel ha]
  exact mul_pos (amplitude_pos ha) (exp_pos _)

private lemma density_moment {a q : ℝ} (ha : 0 < a) (hq : -1 < q) :
    Integrable (fun x => |x| ^ q * density a x) ∧
      (∫ x, |x| ^ q * density a x) =
        2 * amplitude a * precision a ^ (-(q + 1) / a) * (1 / a) *
          Gamma ((q + 1) / a) := by
  simp_rw [density_eq_kernel ha]
  have hi : IntegrableOn (fun x : ℝ => |x| ^ q * (amplitude a * exp (-precision a * |x| ^ a)))
      (Ioi 0) := by
    apply Integrable.congr ((integrableOn_rpow_mul_exp_neg_mul_rpow hq ha (precision_pos ha)).const_mul
      (amplitude a))
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) => ?_
    dsimp only
    rw [abs_of_pos hx]
    ring
  obtain ⟨hf, he⟩ := even_integral (fun x => by simp [abs_neg]) hi
  refine ⟨hf, he.trans ?_⟩
  have hs : (∫ x in Ioi (0 : ℝ), |x| ^ q * (amplitude a * exp (-precision a * |x| ^ a))) =
      ∫ x in Ioi (0 : ℝ), amplitude a * (x ^ q * exp (-precision a * x ^ a)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x (hx : 0 < x)
    dsimp only
    rw [abs_of_pos hx]
    ring
  rw [hs, integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow ha hq (precision_pos ha)]
  ring

private lemma density_moment_simplify {a q : ℝ} (ha : 0 < a) :
    2 * amplitude a * precision a ^ (-(q + 1) / a) * (1 / a) * Gamma ((q + 1) / a) =
      Gamma ((q + 1) / a) / Gamma (1 / a) *
        (Gamma (1 / a) / Gamma (3 / a)) ^ (q / 2) := by
  have h₁ := Gamma_pos_of_pos (show 0 < 1 / a by positivity)
  have h₃ := Gamma_pos_of_pos (show 0 < 3 / a by positivity)
  have he : -(a / 2) * (-(q + 1) / a) = 1 / 2 + q / 2 := by
    field_simp
    <;> ring
  rw [precision, ← Real.rpow_mul (div_nonneg h₁.le h₃.le), he,
    Real.rpow_add (div_pos h₁ h₃), Real.div_rpow h₁.le h₃.le,
    amplitude, Real.sqrt_eq_rpow]
  rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add h₁, Real.rpow_one]
  have h₁' : 0 < Gamma (1 / a) ^ (1 / 2 : ℝ) := by positivity
  have h₃' : 0 < Gamma (3 / a) ^ (1 / 2 : ℝ) := by positivity
  field_simp
  <;> ring

private lemma density_mass {a : ℝ} (ha : 0 < a) :
    Integrable (density a) ∧ (∫ x, density a x) = 1 := by
  have h := density_moment ha (q := 0) (by norm_num)
  rw [density_moment_simplify ha] at h
  have hp : 0 < Gamma a⁻¹ := Gamma_pos_of_pos (inv_pos.mpr ha)
  simpa [hp.ne'] using h

private lemma density_variance {a : ℝ} (ha : 0 < a) :
    Integrable (fun x => x ^ 2 * density a x) ∧ (∫ x, x ^ 2 * density a x) = 1 := by
  have h := density_moment ha (q := 2) (by norm_num)
  rw [density_moment_simplify ha] at h
  have h₁ := Gamma_pos_of_pos (show 0 < 1 / a by positivity)
  have h₃ := Gamma_pos_of_pos (show 0 < 3 / a by positivity)
  norm_num at h
  try simp only [sq_abs] at h
  refine ⟨h.1, h.2.trans ?_⟩
  field_simp
  <;> ring

private noncomputable def cosineKernel (ω x : ℝ) : ℝ := cos (-2 * π * (x * ω))

private lemma real_fourier {f : ℝ → ℝ} (hf : Integrable f) (ω : ℝ) :
    (𝓕 (fun x => (f x : ℂ)) ω).re = ∫ x, cosineKernel ω x * f x := by
  rw [Real.fourier_eq']
  have hi : Integrable (fun x : ℝ =>
      Complex.exp (↑(-2 * π * inner ℝ x ω) * Complex.I) • (f x : ℂ)) := by
    apply hf.norm.mono' (by
      have hm : Continuous (fun x : ℝ => Complex.exp (↑(-2 * π * inner ℝ x ω) * Complex.I)) := by
        simp only [Real.inner_apply]; fun_prop
      simp only [smul_eq_mul]
      exact hm.aestronglyMeasurable.mul (hf.ofReal (𝕜 := ℂ)).aestronglyMeasurable)
    filter_upwards with x
    simp [norm_smul, Complex.norm_exp]
  change Complex.reCLM (∫ x : ℝ, _) = _
  rw [← Complex.reCLM.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with x
  simp [cosineKernel, smul_eq_mul, Complex.mul_re, Complex.exp_re, Real.inner_apply,
    mul_comm x ω]

private lemma cosine_bound (ω x : ℝ) : ‖cosineKernel ω x‖ ≤ 1 := by
  exact abs_cos_le_one _

private lemma gaussian_transform (ω : ℝ) :
    transform 2 ω = exp (-(π ^ 2 / precision 2) * ω ^ 2) := by
  have hp := precision_pos (a := 2) two_pos
  have hd (x : ℝ) : density 2 x = amplitude 2 * exp (-precision 2 * x ^ 2) := by
    rw [density_eq_kernel two_pos, Real.rpow_two, sq_abs]
  have hmass := (density_mass (a := 2) two_pos).2
  simp_rw [hd] at hmass
  rw [integral_const_mul, integral_gaussian] at hmass
  unfold transform
  rw [Real.fourier_eq']
  have he :
      (fun x : ℝ => Complex.exp (↑(-2 * π * inner ℝ x ω) * Complex.I) • (density 2 x : ℂ)) =
        fun x : ℝ => (amplitude 2 : ℂ) *
          (Complex.exp (Complex.I * (↑(-2 * π * ω) : ℂ) * (x : ℂ)) *
            Complex.exp (-(precision 2 : ℂ) * (x : ℂ) ^ 2)) := by
    funext x
    rw [hd]
    simp only [Real.inner_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_pow]
    ring_nf
  rw [he, integral_const_mul, fourierIntegral_gaussian (b := (precision 2 : ℂ)) (by simpa)]
  have hsqrt : ((π : ℂ) / (precision 2 : ℂ)) ^ (1 / 2 : ℂ) =
      (sqrt (π / precision 2) : ℂ) := by
    rw [sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [hsqrt]
  have hexp : -(↑(-2 * π * ω) : ℂ) ^ 2 / (4 * (precision 2 : ℂ)) =
      ((-(π ^ 2 / precision 2) * ω ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re, ← mul_assoc, hmass, one_mul]

private lemma product_integrable {A : Type*} [MeasurableSpace A] {μ : Measure A} [SFinite μ]
    {k : ℝ → A → ℝ} (hm : Measurable (Function.uncurry k))
    (hn : ∀ x u, 0 ≤ k x u) (hi : ∀ x, Integrable (k x) μ)
    (hh : Integrable (fun x => ∫ u, k x u ∂μ)) :
    Integrable (Function.uncurry k) (volume.prod μ) := by
  refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨ae_of_all _ hi, ?_⟩
  simpa only [Function.uncurry, Real.norm_of_nonneg (hn _ _)] using hh

private lemma integral_scaled {f : ℝ → ℝ} (hf : Integrable f) {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => s * f (s * x)) ∧
      (∫ x, s * f (s * x)) = ∫ x, f x := by
  refine ⟨((integrable_comp_mul_left_iff f hs.ne').2 hf).const_mul s, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hs),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]

private lemma scaled_moment {f : ℝ → ℝ} {s w : ℝ} (hs : 0 < s) :
    (∫ x, x ^ 2 * (w * (s * f (s * x)))) =
      w * (s ^ 2)⁻¹ * ∫ x, x ^ 2 * f x := by
  calc
    _ = ∫ x, (w * (s ^ 2)⁻¹) * (s * ((s * x) ^ 2 * f (s * x))) := by
      apply integral_congr_ae
      filter_upwards with x
      field_simp
      <;> ring
    _ = _ := by
      rw [integral_const_mul, integral_const_mul, Measure.integral_comp_mul_left
        (fun x => x ^ 2 * f x), abs_of_pos (inv_pos.mpr hs), smul_eq_mul]
      field_simp

private lemma scale_transfer {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {s w : A → ℝ} (hs : ∀ u, 0 < s u) (hw : ∀ u, 0 ≤ w u)
    (hsm : Measurable s) (hwm : Measurable w)
    (hi : ∀ x, Integrable (fun u => w u * (s u * density b (s u * x))) μ)
    (he : ∀ x, density a x = ∫ u, w u * (s u * density b (s u * x)) ∂μ) :
    ∃ ν : Measure A, IsProbabilityMeasure ν ∧
      Integrable (fun u => (s u ^ 2)⁻¹) ν ∧
      (∫ u, (s u ^ 2)⁻¹ ∂ν) = 1 ∧
      ∀ ω, transform a ω = ∫ u, transform b (ω / s u) ∂ν := by
  let k (x : ℝ) (u : A) := w u * (s u * density b (s u * x))
  have hk (x : ℝ) (u : A) : 0 ≤ k x u :=
    mul_nonneg (hw u) (mul_nonneg (hs u).le (density_pos hb _).le)
  have hkm : Measurable (Function.uncurry k) := by
    have hd := density_measurable hb
    unfold k Function.uncurry
    fun_prop
  have hprod : Integrable (Function.uncurry k) (volume.prod μ) :=
    product_integrable hkm hk hi ((density_mass ha).1.congr (ae_of_all _ he))
  have hw₀ (u : A) : (∫ x, k x u) = w u := by
    rw [show (fun x => k x u) = (fun x => w u * (s u * density b (s u * x))) from rfl,
      integral_const_mul, (integral_scaled (density_mass hb).1 (hs u)).2,
      (density_mass hb).2, mul_one]
  have hwi : Integrable w μ := hprod.swap.integral_prod_left.congr
    (ae_of_all _ hw₀)
  have hw₁ : (∫ u, w u ∂μ) = 1 := by
    simp_rw [← hw₀]
    rw [← integral_integral_swap hprod]
    have hk' : ∀ x, (∫ u, k x u ∂μ) = density a x := fun x => (he x).symm
    simp_rw [hk']
    exact (density_mass ha).2
  let ν := μ.withDensity (fun u => ENNReal.ofReal (w u))
  have hν : IsProbabilityMeasure ν := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hwi (ae_of_all _ hw), hw₁, ENNReal.ofReal_one]
  have hd (f : A → ℝ) : (∫ u, f u ∂ν) = ∫ u, w u * f u ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul (hwm.ennreal_ofReal) (ae_of_all _ fun _ =>
      ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hw _), smul_eq_mul]
  let m (x : ℝ) (u : A) := x ^ 2 * k x u
  have hm (x : ℝ) : (∫ u, m x u ∂μ) = x ^ 2 * density a x := by
    rw [show (fun u => m x u) = (fun u => x ^ 2 * k x u) from rfl, integral_const_mul, ← he]
  have hmprod : Integrable (Function.uncurry m) (volume.prod μ) := by
    refine product_integrable (by unfold m Function.uncurry; fun_prop)
      (fun x u => mul_nonneg (sq_nonneg x) (hk x u))
      (fun x => (hi x).const_mul _) ((density_variance ha).1.congr (ae_of_all _ fun x => (hm x).symm))
  have hm₀ (u : A) : (∫ x, m x u) = w u * (s u ^ 2)⁻¹ := by
    change (∫ x, x ^ 2 * (w u * (s u * density b (s u * x)))) = _
    rw [scaled_moment (hs u), (density_variance hb).2, mul_one]
  have hm₁ : (∫ u, (s u ^ 2)⁻¹ ∂ν) = 1 := by
    rw [hd]
    simp_rw [← hm₀]
    rw [← integral_integral_swap hmprod]
    simp_rw [hm]
    exact (density_variance ha).2
  have hmi : Integrable (fun u => (s u ^ 2)⁻¹) ν := by
    by_contra hn
    rw [integral_undef hn] at hm₁
    exact zero_ne_one hm₁
  refine ⟨ν, hν, hmi, hm₁, fun ω => ?_⟩
  let kω (x : ℝ) (u : A) := cosineKernel ω x * k x u
  have hωprod : Integrable (Function.uncurry kω) (volume.prod μ) := by
    apply hprod.mono'
    · unfold kω Function.uncurry
      have hc : Measurable (cosineKernel ω) := by unfold cosineKernel; fun_prop
      exact ((hc.comp measurable_fst).mul hkm).aestronglyMeasurable
    · refine ae_of_all _ fun z => ?_
      dsimp [kω, Function.uncurry]
      rw [abs_mul, abs_of_nonneg (hk z.1 z.2)]
      exact mul_le_of_le_one_left (hk z.1 z.2) (cosine_bound ω z.1)
  have hω (u : A) : (∫ x, kω x u) = w u * transform b (ω / s u) := by
    rw [show (fun x => kω x u) =
        (fun x => w u * (s u * (cosineKernel (ω / s u) (s u * x) * density b (s u * x)))) by
      funext x
      have h := (hs u).ne'
      unfold kω k cosineKernel
      rw [show s u * x * (ω / s u) = x * ω by field_simp <;> ring]
      ring]
    rw [integral_const_mul, MeasureTheory.integral_const_mul,
      Measure.integral_comp_mul_left (fun x => cosineKernel (ω / s u) x * density b x),
      abs_of_pos (inv_pos.mpr (hs u)), smul_eq_mul, ← mul_assoc (s u),
      mul_inv_cancel₀ (hs u).ne', one_mul, ← real_fourier (density_mass hb).1]
    rfl
  rw [hd, show transform a ω = ∫ x, cosineKernel ω x * density a x from
    real_fourier (density_mass ha).1 ω]
  simp_rw [← hω]
  rw [← integral_integral_swap hωprod]
  apply integral_congr_ae
  filter_upwards with x
  simp only [kω, integral_const_mul]
  rw [he x]


private lemma exp_integrable_nonpos {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] {f : A → ℝ} (hm : Measurable f) (hn : ∀ u, f u ≤ 0) :
    Integrable (fun u => exp (f u)) μ :=
  (integrable_const (1 : ℝ)).mono' (continuous_exp.measurable.comp hm).aestronglyMeasurable
    (ae_of_all _ fun u => by rw [Real.norm_of_nonneg (exp_pos _).le]; exact exp_le_one_iff.mpr (hn u))

private lemma density_scale_mixture {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ ν : Measure Positive, IsProbabilityMeasure ν ∧
      ∃ s : Positive → ℝ, Measurable s ∧ (∀ u, 0 < s u) ∧
        Integrable (fun u => (s u ^ 2)⁻¹) ν ∧ (∫ u, (s u ^ 2)⁻¹ ∂ν) = 1 ∧
        ∀ ω, transform a ω = ∫ u, transform b (ω / s u) ∂ν := by
  have hb : 0 < b := ha.trans_le hab
  let d := a / b
  have hd : 0 < d := div_pos ha hb
  have hd' : d ≤ 1 := (div_le_one hb).mpr hab
  obtain ⟨μ, hμ, hLap⟩ := stable_positive hd hd'
  let s (u : Positive) : ℝ :=
    (precision a ^ (1 / d) * (u : ℝ) / precision b) ^ (1 / b)
  have hpa := precision_pos ha
  have hpb := precision_pos hb
  have hs (u : Positive) : 0 < s u :=
    rpow_pos_of_pos (div_pos (mul_pos (rpow_pos_of_pos hpa _) u.2) hpb) _
  have hsm : Measurable s := by unfold s; fun_prop
  let w (u : Positive) : ℝ := amplitude a / (amplitude b * s u)
  have hwa := amplitude_pos ha
  have hwb := amplitude_pos hb
  have hw (u : Positive) : 0 ≤ w u := (div_pos hwa (mul_pos hwb (hs u))).le
  have hwm : Measurable w := by unfold w; fun_prop
  let t (x : ℝ) : ℝ := precision a ^ (1 / d) * |x| ^ b
  have ht (x : ℝ) : 0 ≤ t x :=
    mul_nonneg (rpow_nonneg hpa.le _) (rpow_nonneg (abs_nonneg _) _)
  have hpow (x : ℝ) : t x ^ d = precision a * |x| ^ a := by
    unfold t
    rw [Real.mul_rpow (rpow_nonneg hpa.le _) (rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul hpa.le, ← Real.rpow_mul (abs_nonneg _),
      one_div_mul_cancel hd.ne', rpow_one]
    rw [show b * d = a by dsimp [d]; field_simp]
  have hk (x : ℝ) (u : Positive) :
      w u * (s u * density b (s u * x)) = amplitude a * exp (-t x * (u : ℝ)) := by
    have hpow' : precision b * |s u * x| ^ b = t x * (u : ℝ) := by
      rw [abs_mul, abs_of_pos (hs u), Real.mul_rpow (hs u).le (abs_nonneg _)]
      unfold s t
      rw [← Real.rpow_mul (div_nonneg (mul_nonneg (rpow_nonneg hpa.le _) u.2.le) hpb.le),
        one_div_mul_cancel hb.ne', rpow_one]
      field_simp
      <;> ring
    rw [density_eq_kernel hb, neg_mul, hpow', ← neg_mul]
    unfold w
    field_simp [(hs u).ne', hwb.ne']
    <;> ring
  have hi (x : ℝ) : Integrable (fun u => w u * (s u * density b (s u * x))) μ := by
    simp_rw [hk]
    apply Integrable.const_mul
    apply exp_integrable_nonpos (by fun_prop)
    exact fun u => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (ht x)) u.2.le
  have he (x : ℝ) : density a x = ∫ u, w u * (s u * density b (s u * x)) ∂μ := by
    simp_rw [hk]
    rw [integral_const_mul, hLap _ (ht x), hpow, density_eq_kernel ha, neg_mul]
  obtain ⟨ν, hν, hni, hn₁, hfourier⟩ := scale_transfer ha hb hs hw hsm hwm hi he
  exact ⟨ν, hν, s, hsm, hs, hni, hn₁, hfourier⟩

private lemma exp_mean_bound {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] {w : A → ℝ} (hi : Integrable w μ)
    (hn : ∀ u, 0 ≤ w u) (hmean : (∫ u, w u ∂μ) = 1)
    {c : ℝ} (hc : 0 ≤ c) :
    exp (-c) ≤ ∫ u, exp (-c * w u) ∂μ := by
  have hf : Integrable (fun u => -c * w u) μ := hi.const_mul _
  have hg : Integrable (fun u => exp (-c * w u)) μ := by
    apply (integrable_const (1 : ℝ)).mono' (continuous_exp.comp_aestronglyMeasurable hf.1)
    refine ae_of_all _ fun u => ?_
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (hn u))
  have h := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (ae_of_all μ fun _ => mem_univ _) hf hg
  rwa [integral_const_mul, hmean, mul_one] at h

private lemma ordering {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb₂ : b ≤ 2) (ω : ℝ) :
    transform b ω ≤ transform a ω := by
  have hb := ha.trans_le hab
  obtain ⟨μ, hμ, s, hsm, hs, hsi, hmean, haF⟩ := density_scale_mixture ha hab
  obtain ⟨ν, hν, r, hrm, hr, _, _, hbF⟩ := density_scale_mixture hb hb₂
  let c : ℝ := π ^ 2 / precision 2 * ω ^ 2
  have hc : 0 ≤ c := mul_nonneg (div_nonneg (sq_nonneg _) (precision_pos two_pos).le) (sq_nonneg _)
  let w (u : Positive) : ℝ := (s u ^ 2)⁻¹
  let k (v : Positive) : ℝ := c * (r v ^ 2)⁻¹
  have hwm : Measurable w := by unfold w; fun_prop
  have hkm : Measurable k := by unfold k; fun_prop
  have hk (v : Positive) : 0 ≤ k v := mul_nonneg hc (inv_nonneg.mpr (sq_nonneg _))
  have hw (u : Positive) : 0 ≤ w u := inv_nonneg.mpr (sq_nonneg _)
  have hF (u : Positive) : transform b (ω / s u) =
      ∫ v, exp (-k v * w u) ∂ν := by
    rw [hbF]
    apply integral_congr_ae
    filter_upwards with v
    rw [gaussian_transform]
    congr 1
    dsimp [k, c, w]
    ring
  have hF₀ : transform b ω = ∫ v, exp (-k v) ∂ν := by
    rw [hbF]
    apply integral_congr_ae
    filter_upwards with v
    rw [gaussian_transform]
    congr 1
    dsimp [k, c]
    ring
  rw [haF, hF₀]
  simp_rw [hF]
  rw [integral_integral_swap (f := fun u v => exp (-k v * w u)) (by
    apply exp_integrable_nonpos (by fun_prop)
    exact fun z => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hk z.2)) (hw z.1))]
  apply integral_mono
  · exact exp_integrable_nonpos hkm.neg (fun v => neg_nonpos.mpr (hk v))
  · have hi : Integrable (Function.uncurry fun (v u : Positive) => exp (-k v * w u))
        (ν.prod μ) := by
      apply exp_integrable_nonpos (by fun_prop)
      exact fun z => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hk z.1)) (hw z.2)
    exact hi.integral_prod_left
  · exact fun v => exp_mean_bound hsi hw hmean (hk v)

end PowerExponentialOrder

theorem OMA.solution : type_of% @OMA.S_mo_444467.main := by
  intro a b ha hab hb ω
  exact PowerExponentialOrder.ordering ha hab hb ω
