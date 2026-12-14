import OMAStatements.S_mo_443003
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Conformal
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open OMA.S_mo_443003

namespace OMA.P_mo_443003

open MeasureTheory Real Set Complex Filter
open scoped Topology ENNReal
open Classical

/-! ### Helper lemmas on polar coordinates, integrability, and norms -/

lemma polarCoord_symm_eq_circleMap (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = circleMap (0 : ℂ) r θ := by
  simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I, Complex.ofReal_cos,
    Complex.ofReal_sin]

lemma norm_circleMap_zero' (r θ : ℝ) : ‖circleMap (0 : ℂ) r θ‖ = |r| := by
  simp [norm_circleMap_zero]

lemma mul_starRingEnd_eq_sq_norm (z : ℂ) :
    z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma starRingEnd_mul_self_eq_sq_norm (z : ℂ) :
    starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_starRingEnd_eq_sq_norm]

lemma norm_one_sub_mul_ge {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    1 - ‖a‖ ≤ ‖1 - a * b‖ := by
  have h1 : ‖a * b‖ ≤ ‖a‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg a) hb.le
  calc
    1 - ‖a‖ ≤ 1 - ‖a * b‖ := sub_le_sub_left h1 1
    _ = ‖(1 : ℂ)‖ - ‖a * b‖ := by simp
    _ ≤ ‖(1 : ℂ) - a * b‖ := norm_sub_norm_le 1 (a * b)

lemma lintegral_norm_inv_ball {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ w in Metric.ball (0 : ℂ) R, ‖‖w‖⁻¹‖ₑ ∂volume =
      ENNReal.ofReal R * ENNReal.ofReal (2 * π) := by
  have hind :
      (∫⁻ w in Metric.ball (0 : ℂ) R, ‖‖w‖⁻¹‖ₑ ∂volume) =
        ∫⁻ w, (Metric.ball (0 : ℂ) R).indicator (fun w : ℂ => ‖‖w‖⁻¹‖ₑ) w ∂volume := by
    rw [lintegral_indicator measurableSet_ball]
  rw [hind, ← Complex.lintegral_comp_polarCoord_symm]
  have hcongr :
      Set.EqOn
        (fun p : ℝ × ℝ =>
          ENNReal.ofReal p.1 •
            (Metric.ball (0 : ℂ) R).indicator (fun w : ℂ => ‖‖w‖⁻¹‖ₑ)
              (Complex.polarCoord.symm p))
        (fun p : ℝ × ℝ => ((Ioo (0 : ℝ) R) ×ˢ Ioo (-π) π).indicator (fun _ => (1 : ℝ≥0∞)) p)
        polarCoord.target := by
    intro p hp
    rw [polarCoord_target, mem_prod, mem_Ioi, mem_Ioo] at hp
    rcases hp with ⟨hp1, hp2⟩
    have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
    by_cases hlt : p.1 < R
    · have hmem : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, hnorm]
        exact hlt
      have hmem' : p ∈ Ioo (0 : ℝ) R ×ˢ Ioo (-π) π := ⟨⟨hp1, hlt⟩, hp2⟩
      simp only [smul_eq_mul, indicator_of_mem hmem, indicator_of_mem hmem', enorm_eq_ofReal_abs,
        abs_inv, abs_norm, hnorm, ← ENNReal.ofReal_mul hp1.le, mul_inv_cancel₀ hp1.ne',
        ENNReal.ofReal_one]
    · have hmem : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, hnorm]
        exact hlt
      have hmem' : p ∉ Ioo (0 : ℝ) R ×ˢ Ioo (-π) π := fun h => hlt h.1.2
      simp only [indicator_of_notMem hmem, indicator_of_notMem hmem', smul_zero]
  rw [polarCoord_target] at hcongr ⊢
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr]
  have hsub : Ioo (0 : ℝ) R ×ˢ Ioo (-π) π ⊆ Ioi (0 : ℝ) ×ˢ Ioo (-π) π :=
    prod_mono (fun _ hx => hx.1) Subset.rfl
  rw [setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    inter_eq_self_of_subset_left hsub]
  simp only [lintegral_const, MeasurableSet.univ, Measure.restrict_apply, univ_inter, one_mul,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero]
  congr 2
  ring

lemma integrableOn_norm_inv_ball (R : ℝ) :
    IntegrableOn (fun w : ℂ => ‖w‖⁻¹) (Metric.ball (0 : ℂ) R) volume := by
  by_cases hR : 0 ≤ R
  · refine ⟨(continuous_norm.measurable.inv).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, lintegral_norm_inv_ball hR]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · have hmt : Metric.ball (0 : ℂ) R = ∅ := Metric.ball_eq_empty.mpr (le_of_not_ge hR)
    simp [hmt]

lemma integral_norm_inv_ball_le {R : ℝ} (hR : 0 ≤ R) :
    ∫ w in Metric.ball (0 : ℂ) R, ‖w‖⁻¹ ∂volume ≤ 2 * π * R := by
  have hint := integrableOn_norm_inv_ball R
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun w => inv_nonneg.mpr (norm_nonneg w))
    hint.1]
  have hlt : (∫⁻ w in Metric.ball (0 : ℂ) R, ENNReal.ofReal ‖w‖⁻¹ ∂volume) =
      ENNReal.ofReal R * ENNReal.ofReal (2 * π) := by
    convert lintegral_norm_inv_ball hR using 2
    ext w
    rw [enorm_eq_ofReal_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w))]
  rw [hlt, ← ENNReal.ofReal_mul hR, ENNReal.toReal_ofReal (mul_nonneg hR (by positivity))]
  linarith

lemma lintegral_sub_inv_ball_le (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ‖(ζ - z)⁻¹‖ₑ ∂volume ≤ ENNReal.ofReal 2 * ENNReal.ofReal (2 * π) := by
  have hsub : Metric.ball (0 : ℂ) 1 ⊆ Metric.ball z 2 := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_zero_right] at hζ hz
    rw [Metric.mem_ball]
    calc dist ζ z ≤ dist ζ 0 + dist 0 z := dist_triangle ζ 0 z
      _ = ‖ζ‖ + ‖z‖ := by simp [dist_zero_right, dist_zero_left]
      _ < 1 + 1 := add_lt_add hζ hz
      _ = 2 := by norm_num
  calc
    ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ‖(ζ - z)⁻¹‖ₑ ∂volume
      ≤ ∫⁻ ζ in Metric.ball z 2, ‖(ζ - z)⁻¹‖ₑ ∂volume := lintegral_mono_set hsub
    _ = ∫⁻ w in Metric.ball (0 : ℂ) 2, ‖‖w‖⁻¹‖ₑ ∂volume := by
        rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
        rw [← lintegral_add_right_eq_self
          (fun w => (Metric.ball (0 : ℂ) 2).indicator (fun x : ℂ => ‖‖x‖⁻¹‖ₑ) w) (-z)]
        congr 1
        ext ζ
        by_cases h : ζ + (-z) ∈ Metric.ball (0 : ℂ) 2
        · have h' : ζ ∈ Metric.ball z 2 := by
            simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg] using h
          simp only [indicator_of_mem h, indicator_of_mem h', sub_eq_add_neg]
          rw [← enorm_norm ((ζ + -z)⁻¹), norm_inv]
        · have h' : ζ ∉ Metric.ball z 2 := by
            simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg] using h
          simp only [indicator_of_notMem h, indicator_of_notMem h']
    _ = ENNReal.ofReal 2 * ENNReal.ofReal (2 * π) := lintegral_norm_inv_ball (by norm_num)

lemma integrableOn_sub_inv_ball (z : ℂ) :
    IntegrableOn (fun ζ : ℂ => ‖ζ - z‖⁻¹) (Metric.ball (0 : ℂ) 1) volume := by
  have hm : Measurable (fun ζ : ℂ => ‖ζ - z‖⁻¹) :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).measurable.inv
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def]
  have hsub : Metric.ball (0 : ℂ) 1 ⊆ Metric.ball z (1 + ‖z‖) := by
    intro ζ hζ
    rw [Metric.mem_ball] at hζ ⊢
    calc dist ζ z ≤ dist ζ 0 + dist 0 z := dist_triangle ζ 0 z
      _ < 1 + ‖z‖ := by simpa [dist_zero_right, dist_zero_left] using add_lt_add_right hζ ‖z‖
  calc
    ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ‖‖ζ - z‖⁻¹‖ₑ ∂volume
      ≤ ∫⁻ ζ in Metric.ball z (1 + ‖z‖), ‖‖ζ - z‖⁻¹‖ₑ ∂volume := lintegral_mono_set hsub
    _ = ∫⁻ w in Metric.ball (0 : ℂ) (1 + ‖z‖), ‖‖w‖⁻¹‖ₑ ∂volume := by
        rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
        rw [← lintegral_add_right_eq_self
          (fun w => (Metric.ball (0 : ℂ) (1 + ‖z‖)).indicator (fun x : ℂ => ‖‖x‖⁻¹‖ₑ) w) (-z)]
        congr 1
        ext ζ
        by_cases h : ζ + (-z) ∈ Metric.ball (0 : ℂ) (1 + ‖z‖)
        · have h' : ζ ∈ Metric.ball z (1 + ‖z‖) := by
            simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg] using h
          simp only [indicator_of_mem h, indicator_of_mem h', sub_eq_add_neg]
        · have h' : ζ ∉ Metric.ball z (1 + ‖z‖) := by
            simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg] using h
          simp only [indicator_of_notMem h, indicator_of_notMem h']
    _ = ENNReal.ofReal (1 + ‖z‖) * ENNReal.ofReal (2 * π) :=
        lintegral_norm_inv_ball (by positivity)
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma integral_sub_inv_ball_le {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ∫ ζ in Metric.ball (0 : ℂ) 1, ‖ζ - z‖⁻¹ ∂volume ≤ 4 * π := by
  have hint := integrableOn_sub_inv_ball z
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ζ => inv_nonneg.mpr (norm_nonneg _))
    hint.1]
  have heq : (∫⁻ ζ in Metric.ball (0 : ℂ) 1, ENNReal.ofReal ‖ζ - z‖⁻¹ ∂volume) =
      ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ‖(ζ - z)⁻¹‖ₑ ∂volume := by
    congr 1
    ext ζ
    rw [← enorm_norm, norm_inv, enorm_eq_ofReal_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  rw [heq]
  calc
    (∫⁻ ζ in Metric.ball (0 : ℂ) 1, ‖(ζ - z)⁻¹‖ₑ ∂volume).toReal
      ≤ (ENNReal.ofReal 2 * ENNReal.ofReal (2 * π)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
          (lintegral_sub_inv_ball_le z hz)
    _ = 4 * π := by
        rw [← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by positivity)]
        ring

lemma integrable_prod_norm_sub_inv :
    Integrable (fun p : ℂ × ℂ => ‖p.2 - p.1‖⁻¹)
      ((volume.restrict (Metric.ball (0 : ℂ) 1)).prod (volume.restrict (Metric.ball (0 : ℂ) 1))) := by
  set μ : Measure ℂ := volume.restrict (Metric.ball (0 : ℂ) 1)
  have hm : Measurable (fun p : ℂ × ℂ => ‖p.2 - p.1‖⁻¹) :=
    (continuous_norm.comp (continuous_snd.sub continuous_fst)).measurable.inv
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def, lintegral_prod _ hm.enorm.aemeasurable]
  have hbound : ∀ᵐ x ∂μ, ∫⁻ y, ‖‖y - x‖⁻¹‖ₑ ∂μ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (2 * π) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have heq : (∫⁻ y, ‖‖y - x‖⁻¹‖ₑ ∂μ) = ∫⁻ ζ in Metric.ball (0 : ℂ) 1, ‖(ζ - x)⁻¹‖ₑ ∂volume := by
      dsimp [μ]
      congr 1; ext y
      rw [← enorm_norm (y - x)⁻¹, norm_inv]
    rw [heq]
    exact lintegral_sub_inv_ball_le x hx
  calc
    ∫⁻ x, ∫⁻ y, ‖‖y - x‖⁻¹‖ₑ ∂μ ∂μ
      ≤ ∫⁻ _, ENNReal.ofReal 2 * ENNReal.ofReal (2 * π) ∂μ := lintegral_mono_ae hbound
    _ = (ENNReal.ofReal 2 * ENNReal.ofReal (2 * π)) * μ univ := by
        rw [lintegral_const, mul_comm]
    _ < ⊤ := by
        refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) ?_
        simp [μ, measure_ball_lt_top]

lemma quasiMeasurePreserving_polarCoord_symm :
    Measure.QuasiMeasurePreserving Complex.polarCoord.symm
      (volume.restrict polarCoord.target) volume := by
  have hc : Continuous (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
    have heq : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) = fun p => circleMap (0 : ℂ) p.1 p.2 :=
      funext fun p => polarCoord_symm_eq_circleMap p.1 p.2
    rw [heq]
    simp only [circleMap]
    fun_prop
  have hm : Measurable (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := hc.measurable
  refine ⟨hm, ?_⟩
  intro s hμ
  set t := toMeasurable volume s
  have ht_meas : MeasurableSet t := measurableSet_toMeasurable volume s
  have ht0 : volume t = 0 := by simp [t, hμ]
  have hmap_t : Measure.map Complex.polarCoord.symm (volume.restrict polarCoord.target) t = 0 := by
    rw [Measure.map_apply hm ht_meas]
    have h0 : ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 • t.indicator (fun _ => (1 : ℝ≥0∞)) (Complex.polarCoord.symm p) ∂volume = 0 := by
      rw [Complex.lintegral_comp_polarCoord_symm (fun z => t.indicator (fun _ => (1 : ℝ≥0∞)) z),
        lintegral_indicator ht_meas, lintegral_one, Measure.restrict_apply_univ, ht0]
    have hm0 : AEMeasurable
        (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • t.indicator (fun _ => (1 : ℝ≥0∞)) (Complex.polarCoord.symm p))
        (volume.restrict polarCoord.target) :=
      ((ENNReal.continuous_ofReal.comp continuous_fst).measurable.aemeasurable).smul
        (((continuous_const.measurable.indicator ht_meas).comp hm).aemeasurable)
    rw [lintegral_eq_zero_iff' hm0] at h0
    have hae : ∀ᵐ p ∂(volume.restrict polarCoord.target),
        p ∉ Complex.polarCoord.symm ⁻¹' t := by
      filter_upwards [h0, ae_restrict_mem (by rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo)]
        with p hp hpt
      rw [polarCoord_target, mem_prod, mem_Ioi] at hpt
      intro hmem
      change Complex.polarCoord.symm p ∈ t at hmem
      have hpos : ENNReal.ofReal p.1 ≠ 0 := (ENNReal.ofReal_pos.mpr hpt.1).ne'
      simp only [smul_eq_mul, indicator_of_mem hmem, mul_one] at hp
      exact hpos hp
    have h0' := ae_iff.mp hae
    have hset : {a : ℝ × ℝ | ¬a ∉ Complex.polarCoord.symm ⁻¹' t} = Complex.polarCoord.symm ⁻¹' t := by
      ext a; simp
    rwa [hset] at h0'
  exact measure_mono_null (subset_toMeasurable volume s) hmap_t

lemma integrable_comp_polarCoord_symm {f : ℂ → ℂ} (hf : Integrable f volume) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p))
      polarCoord.target volume := by
  refine ⟨?_, ?_⟩
  · exact (continuous_fst.aestronglyMeasurable).smul
      (hf.1.comp_quasiMeasurePreserving quasiMeasurePreserving_polarCoord_symm)
  · rw [hasFiniteIntegral_def]
    have hcongr :
        (∫⁻ p in polarCoord.target,
          ‖p.1 • f (Complex.polarCoord.symm p)‖ₑ ∂volume) =
          ∫⁻ p in polarCoord.target,
            ENNReal.ofReal p.1 • ‖f (Complex.polarCoord.symm p)‖ₑ ∂volume := by
      refine setLIntegral_congr_fun
        (by rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
      rw [polarCoord_target] at hp
      have hp1 : 0 < p.1 := hp.1
      rw [enorm_smul, Real.enorm_eq_ofReal_abs, abs_of_pos hp1, smul_eq_mul]
    rw [hcongr, Complex.lintegral_comp_polarCoord_symm (fun z => ‖f z‖ₑ)]
    exact hf.2

lemma integral_ball_polar {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : IntegrableOn f (Metric.ball (0 : ℂ) R) volume) :
    (∫ ζ in Metric.ball (0 : ℂ) R, f ζ ∂volume) =
      ∫ r in Ioo (0 : ℝ) R, (r : ℂ) * ∫ θ in (-π)..π, f (circleMap (0 : ℂ) r θ) := by
  have hind : Integrable (fun ζ => (Metric.ball (0 : ℂ) R).indicator f ζ) volume :=
    (integrable_indicator_iff measurableSet_ball).mpr hf
  have hpol : IntegrableOn (fun p : ℝ × ℝ => p.1 • (Metric.ball (0 : ℂ) R).indicator f (Complex.polarCoord.symm p))
      (Ioi (0 : ℝ) ×ˢ Ioo (-π) π) volume := by
    rw [← polarCoord_target]
    exact integrable_comp_polarCoord_symm hind
  rw [← integral_indicator measurableSet_ball, ← Complex.integral_comp_polarCoord_symm,
    polarCoord_target, Measure.volume_eq_prod, setIntegral_prod _ hpol]
  rw [← integral_indicator measurableSet_Ioi]
  conv_rhs => rw [← integral_indicator measurableSet_Ioo]
  congr 1
  ext r
  by_cases hr : r ∈ Ioo (0 : ℝ) R
  · have hr0 : r ∈ Ioi (0 : ℝ) := hr.1
    simp only [indicator_of_mem hr, indicator_of_mem hr0]
    have hcongr : Set.EqOn
        (fun θ => r • (Metric.ball (0 : ℂ) R).indicator f (Complex.polarCoord.symm (r, θ)))
        (fun θ => (r : ℂ) * f (circleMap (0 : ℂ) r θ)) (Ioo (-π) π) := by
      intro θ _
      dsimp only
      rw [polarCoord_symm_eq_circleMap]
      have hmem : circleMap (0 : ℂ) r θ ∈ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, norm_circleMap_zero', abs_of_pos hr.1]
        exact hr.2
      rw [indicator_of_mem hmem, Complex.real_smul]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),
      intervalIntegral.integral_const_mul]
  · by_cases hr0 : r ∈ Ioi (0 : ℝ)
    · simp only [indicator_of_notMem hr, indicator_of_mem hr0]
      refine setIntegral_eq_zero_of_forall_eq_zero fun θ _ => ?_
      have hnot : Complex.polarCoord.symm (r, θ) ∉ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hr0]
        exact fun h => hr ⟨hr0, h⟩
      simp only [indicator_of_notMem hnot, smul_zero]
    · simp [indicator_of_notMem hr, indicator_of_notMem hr0]

/-! ### Part 1: canonicalSol u = cauchyTransform u - bergmanProj (cauchyTransform u) -/

lemma theta_integral_bergmanKernel_div_sub {z ξ : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hr_ne : r ≠ ‖ξ‖) :
    (∫ θ in (-π)..π, bergmanKernel z (circleMap (0 : ℂ) r θ) / (ξ - circleMap (0 : ℂ) r θ)) =
      if r < ‖ξ‖ then 2 * ξ / (ξ - z * ((r : ℂ) ^ 2)) ^ 2 else 0 := by
  have hr_pos : 0 < r := hr.1
  have hr_lt : r < 1 := hr.2
  have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have ha_norm : ‖z * ((r : ℂ) ^ 2)‖ < r := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    nlinarith [norm_nonneg z]
  set a : ℂ := z * ((r : ℂ) ^ 2)
  have ha_lt : ‖a‖ < r := ha_norm
  have ha_ball : a ∈ Metric.ball (0 : ℂ) r := by
    simpa [Metric.mem_ball, dist_zero_right] using ha_norm
  have hper : Function.Periodic
      (fun θ => bergmanKernel z (circleMap (0 : ℂ) r θ) / (ξ - circleMap (0 : ℂ) r θ)) (2 * π) := by
    intro θ
    simp [periodic_circleMap 0 r θ]
  have hshift :
      (∫ θ in (-π)..π, bergmanKernel z (circleMap (0 : ℂ) r θ) / (ξ - circleMap (0 : ℂ) r θ)) =
        ∫ θ in (0 : ℝ)..(2 * π),
          bergmanKernel z (circleMap (0 : ℂ) r θ) / (ξ - circleMap (0 : ℂ) r θ) := by
    have h := hper.intervalIntegral_add_eq (-π) 0
    have h1 : -π + 2 * π = π := by ring
    have h2 : (0 : ℝ) + 2 * π = 2 * π := by ring
    rw [h1, h2] at h
    exact h
  rw [hshift]
  have hcirc :
      (∫ θ in (0 : ℝ)..(2 * π),
          bergmanKernel z (circleMap (0 : ℂ) r θ) / (ξ - circleMap (0 : ℂ) r θ)) =
        (Complex.I)⁻¹ * ∮ w in C((0 : ℂ), r), (bergmanKernel z w / (ξ - w)) / w := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    congr 1
    ext θ
    have hw : circleMap (0 : ℂ) r θ ≠ 0 := by simp [circleMap, hr_pos.ne', Complex.exp_ne_zero]
    rw [deriv_circleMap, smul_eq_mul]
    field_simp [hw, Complex.I_ne_zero] <;> ring
  rw [hcirc]
  have hrew :
      (∮ w in C((0 : ℂ), r), (bergmanKernel z w / (ξ - w)) / w) =
        ((π : ℂ)⁻¹) * ∮ w in C((0 : ℂ), r), w / ((w - a) ^ 2 * (ξ - w)) := by
    rw [← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hr_pos.le fun w hw => ?_
    rw [Metric.mem_sphere, dist_zero_right] at hw
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hw
      linarith
    have hconj : starRingEnd ℂ w = ((r : ℂ) ^ 2) / w := by
      apply eq_div_of_mul_eq hw0
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
      norm_cast
    simp only [bergmanKernel, a]
    rw [hconj]
    have h1 : 1 - z * (((r : ℂ) ^ 2) / w) = (w - z * ((r : ℂ) ^ 2)) / w := by
      field_simp [hw0]
    rw [h1]
    field_simp [hw0, Real.pi_ne_zero] <;> ring
  rw [hrew]
  by_cases hxa : ξ = a
  · have hnot : ¬ (r < ‖ξ‖) := by rw [hxa]; linarith [ha_lt]
    rw [if_neg hnot]
    have hc0 : (∮ w in C((0 : ℂ), r), w / ((w - a) ^ 2 * (ξ - w))) = 0 := by
      have hcongr : Set.EqOn
          (fun w : ℂ => w / ((w - a) ^ 2 * (ξ - w)))
          (fun w : ℂ => (-1 : ℂ) * ((w - a) ^ (-2 : ℤ)) - a * ((w - a) ^ (-3 : ℤ)))
          (Metric.sphere (0 : ℂ) r) := by
        intro w hw
        dsimp only
        rw [Metric.mem_sphere, dist_zero_right] at hw
        have hwa : w - a ≠ 0 := sub_ne_zero.mpr fun h => by
          rw [h] at hw
          linarith [ha_lt]
        rw [hxa]
        have hneg : a - w = -(w - a) := by ring
        rw [hneg]
        have h2 : (w - a) ^ (-2 : ℤ) = ((w - a) ^ 2)⁻¹ := by
          rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast]
        have h3 : (w - a) ^ (-3 : ℤ) = ((w - a) ^ 3)⁻¹ := by
          rw [show (-3 : ℤ) = -(3 : ℕ) from rfl, zpow_neg, zpow_natCast]
        rw [h2, h3]
        field_simp [hwa]
        ring
      rw [circleIntegral.integral_congr hr_pos.le hcongr]
      have hc1 : CircleIntegrable (fun w : ℂ => (-1 : ℂ) * ((w - a) ^ (-2 : ℤ))) 0 r := by
        refine ContinuousOn.circleIntegrable hr_pos.le ?_
        refine continuousOn_const.mul
          (ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) (-2) fun w hw =>
            Or.inl (sub_ne_zero.mpr fun h => by
              rw [Metric.mem_sphere, dist_zero_right] at hw
              have h' : w = a := by simpa using h
              rw [h'] at hw
              linarith [ha_lt]))
      have hc2 : CircleIntegrable (fun w : ℂ => a * ((w - a) ^ (-3 : ℤ))) 0 r := by
        refine ContinuousOn.circleIntegrable hr_pos.le ?_
        refine continuousOn_const.mul
          (ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) (-3) fun w hw =>
            Or.inl (sub_ne_zero.mpr fun h => by
              rw [Metric.mem_sphere, dist_zero_right] at hw
              have h' : w = a := by simpa using h
              rw [h'] at hw
              linarith [ha_lt]))
      have hsub :
          (∮ w in C((0 : ℂ), r), (-1 : ℂ) * ((w - a) ^ (-2 : ℤ)) - a * ((w - a) ^ (-3 : ℤ))) =
            (∮ w in C((0 : ℂ), r), (-1 : ℂ) * ((w - a) ^ (-2 : ℤ))) -
              ∮ w in C((0 : ℂ), r), a * ((w - a) ^ (-3 : ℤ)) :=
        circleIntegral.integral_sub hc1 hc2
      rw [hsub, circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
        circleIntegral.integral_sub_zpow_of_ne (by decide : (-2 : ℤ) ≠ -1) 0 a r,
        circleIntegral.integral_sub_zpow_of_ne (by decide : (-3 : ℤ) ≠ -1) 0 a r]
      simp
    rw [hc0, mul_zero, mul_zero]
  · have hxa' : ξ - a ≠ 0 := sub_ne_zero.mpr hxa
    have hpf : Set.EqOn
        (fun w : ℂ => w / ((w - a) ^ 2 * (ξ - w)))
        (fun w : ℂ =>
          (-(ξ / (ξ - a) ^ 2)) * (w - ξ)⁻¹ + (ξ / (ξ - a) ^ 2) * (w - a)⁻¹ +
            (a / (ξ - a)) * ((w - a) ^ (-2 : ℤ)))
        (Metric.sphere (0 : ℂ) r) := by
      intro w hw
      dsimp only
      rw [Metric.mem_sphere, dist_zero_right] at hw
      have hwa : w - a ≠ 0 := sub_ne_zero.mpr fun h => by rw [h] at hw; linarith [ha_lt]
      have hwξ : ξ - w ≠ 0 := sub_ne_zero.mpr fun h => by rw [← h] at hw; exact hr_ne hw.symm
      have hwξ' : w - ξ ≠ 0 := fun h => hwξ (by rw [sub_eq_zero] at h ⊢; exact h.symm)
      have h2 : (w - a) ^ (-2 : ℤ) = ((w - a) ^ 2)⁻¹ := by
        rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast]
      rw [h2]
      field_simp [hwa, hwξ, hwξ', hxa']
      ring
    rw [circleIntegral.integral_congr hr_pos.le hpf]
    have hint1 : CircleIntegrable (fun w : ℂ => (-(ξ / (ξ - a) ^ 2)) * (w - ξ)⁻¹) 0 r := by
      refine ContinuousOn.circleIntegrable hr_pos.le ?_
      refine continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ fun w hw => ?_)
      rw [Metric.mem_sphere, dist_zero_right] at hw
      exact sub_ne_zero.mpr fun h => hr_ne (by
        have h' : w = ξ := by simpa using h
        rw [← h', hw])
    have hint2 : CircleIntegrable (fun w : ℂ => (ξ / (ξ - a) ^ 2) * (w - a)⁻¹) 0 r := by
      refine ContinuousOn.circleIntegrable hr_pos.le ?_
      refine continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ fun w hw => ?_)
      rw [Metric.mem_sphere, dist_zero_right] at hw
      exact sub_ne_zero.mpr fun h => by
        have h' : w = a := by simpa using h
        rw [h'] at hw
        linarith [ha_lt]
    have hint3 : CircleIntegrable (fun w : ℂ => (a / (ξ - a)) * ((w - a) ^ (-2 : ℤ))) 0 r := by
      refine ContinuousOn.circleIntegrable hr_pos.le ?_
      refine continuousOn_const.mul
        (ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) (-2) fun w hw =>
          Or.inl (sub_ne_zero.mpr fun h => by
            rw [Metric.mem_sphere, dist_zero_right] at hw
            have h' : w = a := by simpa using h
            rw [h'] at hw
            linarith [ha_lt]))
    have hsum1 :
        (∮ w in C((0 : ℂ), r),
          (-(ξ / (ξ - a) ^ 2)) * (w - ξ)⁻¹ + (ξ / (ξ - a) ^ 2) * (w - a)⁻¹ +
            (a / (ξ - a)) * ((w - a) ^ (-2 : ℤ))) =
          (∮ w in C((0 : ℂ), r),
            (-(ξ / (ξ - a) ^ 2)) * (w - ξ)⁻¹ + (ξ / (ξ - a) ^ 2) * (w - a)⁻¹) +
            ∮ w in C((0 : ℂ), r), (a / (ξ - a)) * ((w - a) ^ (-2 : ℤ)) :=
      circleIntegral.integral_add (hint1.add hint2) hint3
    have hsum2 :
        (∮ w in C((0 : ℂ), r),
          (-(ξ / (ξ - a) ^ 2)) * (w - ξ)⁻¹ + (ξ / (ξ - a) ^ 2) * (w - a)⁻¹) =
          (∮ w in C((0 : ℂ), r), (-(ξ / (ξ - a) ^ 2)) * (w - ξ)⁻¹) +
            ∮ w in C((0 : ℂ), r), (ξ / (ξ - a) ^ 2) * (w - a)⁻¹ :=
      circleIntegral.integral_add hint1 hint2
    rw [hsum1, hsum2,
      circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
      circleIntegral.integral_const_mul,
      circleIntegral.integral_sub_inv_of_mem_ball ha_ball,
      circleIntegral.integral_sub_zpow_of_ne (by decide : (-2 : ℤ) ≠ -1) 0 a r]
    by_cases hr_lt_ξ : r < ‖ξ‖
    · rw [if_pos hr_lt_ξ]
      have hξ_out : ∀ w ∈ Metric.closedBall (0 : ℂ) r, w - ξ ≠ 0 := by
        intro w hw h0
        rw [Metric.mem_closedBall, dist_zero_right] at hw
        rw [sub_eq_zero.mp h0] at hw
        linarith
      have hd : DiffContOnCl ℂ (fun w : ℂ => (w - ξ)⁻¹) (Metric.ball (0 : ℂ) r) := by
        refine DifferentiableOn.diffContOnCl ?_
        intro w hw
        have hw' : w ∈ Metric.closedBall (0 : ℂ) r := Metric.closure_ball_subset_closedBall hw
        exact ((differentiableAt_id.sub_const ξ).inv (hξ_out w hw')).differentiableWithinAt
      rw [hd.circleIntegral_eq_zero hr_pos.le]
      field_simp [Complex.I_ne_zero, Real.pi_ne_zero, hxa']
      ring
    · rw [if_neg hr_lt_ξ]
      have hξ_in : ξ ∈ Metric.ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_le_of_ne (le_of_not_gt hr_lt_ξ) hr_ne.symm
      rw [circleIntegral.integral_sub_inv_of_mem_ball hξ_in]
      ring

lemma integral_bergmanKernel_div_sub {z ξ : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hξ : ξ ∈ Metric.ball (0 : ℂ) 1) :
    (∫ ζ in Metric.ball (0 : ℂ) 1, bergmanKernel z ζ / (ξ - ζ) ∂volume) =
      starRingEnd ℂ ξ / (1 - starRingEnd ℂ ξ * z) := by
  have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz_norm
  have hm : Measurable (fun ζ : ℂ => bergmanKernel z ζ / (ξ - ζ)) := by
    refine Measurable.div ?_ (measurable_const.sub measurable_id)
    exact (measurable_const.mul ((measurable_const.sub (measurable_const.mul
      Complex.continuous_conj.measurable)).pow_const 2)).inv
  have hint : IntegrableOn (fun ζ => bergmanKernel z ζ / (ξ - ζ)) (Metric.ball (0 : ℂ) 1) volume := by
    refine Integrable.mono' ((integrableOn_sub_inv_ball ξ).const_mul ((π * (1 - ‖z‖) ^ 2)⁻¹))
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
    have hζ_norm : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    have h1zζ : 1 - ‖z‖ ≤ ‖1 - z * starRingEnd ℂ ζ‖ := by
      refine norm_one_sub_mul_ge hz_norm ?_
      simpa [Complex.norm_conj] using hζ_norm
    have hbk : ‖bergmanKernel z ζ‖ ≤ (π * (1 - ‖z‖) ^ 2)⁻¹ := by
      rw [bergmanKernel, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, norm_pow]
      gcongr
    rw [norm_div, div_eq_mul_inv, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right hbk (inv_nonneg.mpr (norm_nonneg _))
  rw [integral_ball_polar zero_lt_one hint]
  have hae : ∀ᵐ (r : ℝ) ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ((r : ℂ)) * (∫ θ in (-π)..π, bergmanKernel z (circleMap (0 : ℂ) r θ) / (ξ - circleMap (0 : ℂ) r θ)) =
        if r < ‖ξ‖ then (2 * (r : ℂ) * ξ) / (ξ - z * ((r : ℂ) ^ 2)) ^ 2 else 0 := by
    have hne : ({‖ξ‖}ᶜ : Set ℝ) ∈ ae volume := compl_mem_ae_iff.mpr volume_singleton
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne] with r hr hr_ne
    rw [mem_singleton_iff] at hr_ne
    rw [theta_integral_bergmanKernel_div_sub hz hr hr_ne]
    split_ifs <;> ring
  rw [integral_congr_ae hae]
  by_cases hξ0 : ξ = 0
  · subst hξ0
    simp only [norm_zero]
    rw [setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_]
    · simp
    · simp [not_lt.mpr hr.1.le]
  · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    have hξ_lt : ‖ξ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hξ
    have hind_eq :
        (∫ r in Ioo (0 : ℝ) 1,
          if r < ‖ξ‖ then (2 * (r : ℂ) * ξ) / (ξ - z * ((r : ℂ) ^ 2)) ^ 2 else 0 ∂volume) =
          ∫ r in (0 : ℝ)..‖ξ‖, (2 * (r : ℂ) * ξ) / (ξ - z * ((r : ℂ) ^ 2)) ^ 2 := by
      rw [intervalIntegral.integral_of_le hξ_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1
      ext r
      by_cases h1 : r ∈ Ioo (0 : ℝ) ‖ξ‖
      · have h2 : r ∈ Ioo (0 : ℝ) 1 := ⟨h1.1, h1.2.trans hξ_lt⟩
        simp [indicator_of_mem h1, indicator_of_mem h2, h1.2]
      · by_cases h2 : r ∈ Ioo (0 : ℝ) 1
        · have hnot : ¬ (r < ‖ξ‖) := fun hlt => h1 ⟨h2.1, hlt⟩
          simp [indicator_of_mem h2, hnot]
        · simp [indicator_of_notMem h1, indicator_of_notMem h2]
    rw [hind_eq]
    have hden_ne : ∀ r ∈ uIcc (0 : ℝ) ‖ξ‖, ξ - z * ((r : ℂ) ^ 2) ≠ 0 := by
      intro r hr
      rw [uIcc_of_le hξ_pos.le, mem_Icc] at hr
      intro h0
      have h1 : ‖ξ‖ = ‖z * ((r : ℂ) ^ 2)‖ := by rw [sub_eq_zero.mp h0]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1] at h1
      have h2 : ‖z‖ * r ^ 2 ≤ ‖z‖ * ‖ξ‖ := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
        nlinarith [hr.1, hr.2, hξ_lt]
      have h3 : ‖z‖ * ‖ξ‖ < ‖ξ‖ := by nlinarith [hz_norm, hξ_pos]
      linarith
    have hderiv : ∀ r ∈ uIcc (0 : ℝ) ‖ξ‖,
        HasDerivAt (fun t : ℝ => ((t : ℂ) ^ 2) / (ξ - z * ((t : ℂ) ^ 2)))
          ((2 * (r : ℂ) * ξ) / (ξ - z * ((r : ℂ) ^ 2)) ^ 2) r := by
      intro r hr
      have hnum : HasDerivAt (fun t : ℝ => ((t : ℂ) ^ 2)) (2 * (r : ℂ)) r :=
        ((hasDerivAt_id' r).ofReal_comp.pow 2).congr_deriv (by push_cast; ring)
      have hden : HasDerivAt (fun t : ℝ => ξ - z * ((t : ℂ) ^ 2)) (-(z * (2 * (r : ℂ)))) r :=
        ((hasDerivAt_const r ξ).sub (hnum.const_mul z)).congr_deriv (by ring)
      refine (hnum.div hden (hden_ne r hr)).congr_deriv ?_
      field_simp [hden_ne r hr] <;> ring
    have hcont : ContinuousOn (fun t : ℝ => (2 * (t : ℂ) * ξ) / (ξ - z * ((t : ℂ) ^ 2)) ^ 2)
        (uIcc (0 : ℝ) ‖ξ‖) := by
      refine ContinuousOn.div (by fun_prop) ?_ (fun t ht => pow_ne_zero 2 (hden_ne t ht))
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have hne_end : 1 - starRingEnd ℂ ξ * z ≠ 0 := by
      intro h0
      have h1 : 1 - ‖starRingEnd ℂ ξ‖ ≤ ‖1 - starRingEnd ℂ ξ * z‖ := by
        refine norm_one_sub_mul_ge ?_ hz_norm
        simpa [Complex.norm_conj] using hξ_lt
      rw [h0, norm_zero, Complex.norm_conj] at h1
      linarith
    have hsq : ((‖ξ‖ : ℂ) ^ 2) = ξ * starRingEnd ℂ ξ := by
      rw [← Complex.ofReal_pow, mul_starRingEnd_eq_sq_norm]
    simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_zero]
    rw [hsq]
    field_simp [hξ0, hne_end] <;> ring

lemma integrableOn_u_div_sub {u : ℂ → ℂ} (hu_meas : AEStronglyMeasurable u (volume.restrict (Metric.ball (0 : ℂ) 1)))
    {M : ℝ} (hu_bdd : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖u ζ‖ ≤ M) (z : ℂ) :
    IntegrableOn (fun ζ => u ζ / (ζ - z)) (Metric.ball (0 : ℂ) 1) volume := by
  refine Integrable.mono' ((integrableOn_sub_inv_ball z).const_mul (max M 0)) ?_ ?_
  · have heq : (fun ζ => u ζ / (ζ - z)) = fun ζ => u ζ * (ζ - z)⁻¹ := by
      ext ζ; rw [div_eq_mul_inv]
    rw [heq]
    exact hu_meas.mul (continuous_id.sub continuous_const).measurable.inv.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
    rw [norm_div, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((hu_bdd ζ hζ).trans (le_max_left M 0))
      (inv_nonneg.mpr (norm_nonneg _))

lemma bergmanProj_cauchyTransform_eq {u : ℂ → ℂ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Metric.ball (0 : ℂ) 1)))
    {M : ℝ} (hu_bdd : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖u ζ‖ ≤ M)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bergmanProj (cauchyTransform u) z =
      -(π : ℂ)⁻¹ * ∫ ξ in Metric.ball (0 : ℂ) 1,
        (starRingEnd ℂ ξ / (1 - starRingEnd ℂ ξ * z)) * u ξ ∂volume := by
  set μ : Measure ℂ := volume.restrict (Metric.ball (0 : ℂ) 1)
  have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz_norm
  have hprod_int : Integrable
      (fun p : ℂ × ℂ => bergmanKernel z p.1 * (u p.2 / (p.2 - p.1))) (μ.prod μ) := by
    refine Integrable.mono'
      (integrable_prod_norm_sub_inv.const_mul ((π * (1 - ‖z‖) ^ 2)⁻¹ * max M 0)) ?_ ?_
    · have hm1 : AEStronglyMeasurable (fun p : ℂ × ℂ => bergmanKernel z p.1) (μ.prod μ) := by
        have hm : Measurable (fun ζ : ℂ => bergmanKernel z ζ) :=
          (measurable_const.mul ((measurable_const.sub (measurable_const.mul
            Complex.continuous_conj.measurable)).pow_const 2)).inv
        exact (hm.comp measurable_fst).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun p : ℂ × ℂ => u p.2 / (p.2 - p.1)) (μ.prod μ) := by
        have heq : (fun p : ℂ × ℂ => u p.2 / (p.2 - p.1)) = fun p => u p.2 * (p.2 - p.1)⁻¹ := by
          ext p; rw [div_eq_mul_inv]
        have hm_u : AEStronglyMeasurable (fun p : ℂ × ℂ => u p.2) (μ.prod μ) :=
          hu_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
        rw [heq]
        exact hm_u.mul (continuous_snd.sub continuous_fst).measurable.inv.aestronglyMeasurable
      exact hm1.mul hm2
    · have hmem_prod : ∀ᵐ p : ℂ × ℂ ∂(μ.prod μ), p ∈ Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1 := by
        dsimp [μ]
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)
      filter_upwards [hmem_prod] with p hp
      have hp1 : ‖p.1‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hp.1
      have h1zζ : 1 - ‖z‖ ≤ ‖1 - z * starRingEnd ℂ p.1‖ := by
        refine norm_one_sub_mul_ge hz_norm ?_
        simpa [Complex.norm_conj] using hp1
      have hbk : ‖bergmanKernel z p.1‖ ≤ (π * (1 - ‖z‖) ^ 2)⁻¹ := by
        rw [bergmanKernel, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, norm_pow]
        gcongr
      rw [norm_mul, norm_div, div_eq_mul_inv]
      calc
        ‖bergmanKernel z p.1‖ * (‖u p.2‖ * ‖p.2 - p.1‖⁻¹)
          ≤ (π * (1 - ‖z‖) ^ 2)⁻¹ * (max M 0 * ‖p.2 - p.1‖⁻¹) := by
            refine mul_le_mul hbk
              (mul_le_mul_of_nonneg_right ((hu_bdd p.2 hp.2).trans (le_max_left M 0))
                (inv_nonneg.mpr (norm_nonneg _)))
              (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _)))
              (inv_nonneg.mpr (mul_nonneg Real.pi_pos.le (sq_nonneg _)))
        _ = (π * (1 - ‖z‖) ^ 2)⁻¹ * max M 0 * ‖p.2 - p.1‖⁻¹ := by ring
  have hprod_eq :
      (∫ ζ in Metric.ball (0 : ℂ) 1, ∫ ξ in Metric.ball (0 : ℂ) 1,
        bergmanKernel z ζ * (u ξ / (ξ - ζ)) ∂volume ∂volume) =
        ∫ ξ in Metric.ball (0 : ℂ) 1, ∫ ζ in Metric.ball (0 : ℂ) 1,
          bergmanKernel z ζ * (u ξ / (ξ - ζ)) ∂volume ∂volume :=
    integral_integral_swap hprod_int
  calc
    bergmanProj (cauchyTransform u) z
      = ∫ ζ in Metric.ball (0 : ℂ) 1,
          (-(π : ℂ)⁻¹) * (bergmanKernel z ζ * ∫ ξ in Metric.ball (0 : ℂ) 1, u ξ / (ξ - ζ)) := by
          refine setIntegral_congr_fun measurableSet_ball fun ζ _ => ?_
          simp only [cauchyTransform]
          ring
    _ = -(π : ℂ)⁻¹ * ∫ ζ in Metric.ball (0 : ℂ) 1,
          bergmanKernel z ζ * ∫ ξ in Metric.ball (0 : ℂ) 1, u ξ / (ξ - ζ) := by
          rw [integral_const_mul]
    _ = -(π : ℂ)⁻¹ * ∫ ζ in Metric.ball (0 : ℂ) 1, ∫ ξ in Metric.ball (0 : ℂ) 1,
          bergmanKernel z ζ * (u ξ / (ξ - ζ)) := by
          congr 1
          refine setIntegral_congr_fun measurableSet_ball fun ζ _ => ?_
          rw [← integral_const_mul]
    _ = -(π : ℂ)⁻¹ * ∫ ξ in Metric.ball (0 : ℂ) 1, ∫ ζ in Metric.ball (0 : ℂ) 1,
          bergmanKernel z ζ * (u ξ / (ξ - ζ)) := by
          rw [hprod_eq]
    _ = -(π : ℂ)⁻¹ * ∫ ξ in Metric.ball (0 : ℂ) 1,
          (starRingEnd ℂ ξ / (1 - starRingEnd ℂ ξ * z)) * u ξ := by
          congr 1
          refine setIntegral_congr_fun measurableSet_ball fun ξ hξ => ?_
          have hrew : (∫ ζ in Metric.ball (0 : ℂ) 1, bergmanKernel z ζ * (u ξ / (ξ - ζ))) =
              u ξ * ∫ ζ in Metric.ball (0 : ℂ) 1, bergmanKernel z ζ / (ξ - ζ) := by
            rw [← integral_const_mul]
            congr 1
            ext ζ
            ring
          rw [hrew, integral_bergmanKernel_div_sub hz hξ]
          ring

lemma part1_identity {u : ℂ → ℂ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Metric.ball (0 : ℂ) 1)))
    {M : ℝ} (hu_bdd : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖u ζ‖ ≤ M)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    canonicalSol u z = cauchyTransform u z - bergmanProj (cauchyTransform u) z := by
  have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hint1 : IntegrableOn (fun ζ => u ζ / (ζ - z)) (Metric.ball (0 : ℂ) 1) volume :=
    integrableOn_u_div_sub hu_meas hu_bdd z
  have hint2 : IntegrableOn (fun ζ => (starRingEnd ℂ ζ / (1 - starRingEnd ℂ ζ * z)) * u ζ)
      (Metric.ball (0 : ℂ) 1) volume := by
    refine Integrable.mono'
      ((integrableOn_const (C := ((1 - ‖z‖)⁻¹ * max M 0)) (hs := measure_ball_lt_top.ne)))
      ?_ ?_
    · have hm : Measurable (fun ζ : ℂ => starRingEnd ℂ ζ / (1 - starRingEnd ℂ ζ * z)) :=
        Complex.continuous_conj.measurable.div
          (measurable_const.sub (Complex.continuous_conj.measurable.mul measurable_const))
      exact hm.aestronglyMeasurable.mul hu_meas
    · filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      have hζ_norm : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
      have h1zζ : 1 - ‖z‖ ≤ ‖1 - starRingEnd ℂ ζ * z‖ := by
        rw [mul_comm]
        refine norm_one_sub_mul_ge hz_norm ?_
        simpa [Complex.norm_conj] using hζ_norm
      have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz_norm
      rw [norm_mul, norm_div, Complex.norm_conj, div_eq_mul_inv]
      refine mul_le_mul ?_ ((hu_bdd ζ hζ).trans (le_max_left M 0)) (norm_nonneg _)
        (inv_nonneg.mpr h1z.le)
      calc
        ‖ζ‖ * ‖1 - starRingEnd ℂ ζ * z‖⁻¹
          ≤ 1 * (1 - ‖z‖)⁻¹ := mul_le_mul hζ_norm.le (inv_anti₀ h1z h1zζ)
            (inv_nonneg.mpr (norm_nonneg _)) zero_le_one
        _ = (1 - ‖z‖)⁻¹ := one_mul _
  have hae : ∀ᵐ ζ ∂(volume.restrict (Metric.ball (0 : ℂ) 1)),
      ((1 - ((‖ζ‖ : ℝ) ^ 2 : ℂ)) * u ζ) / ((1 - starRingEnd ℂ ζ * z) * (ζ - z)) =
        u ζ / (ζ - z) - (starRingEnd ℂ ζ / (1 - starRingEnd ℂ ζ * z)) * u ζ := by
    have hne : ({z}ᶜ : Set ℂ) ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton z)
    filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hne] with ζ hζ hζz
    have hζ_norm : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    have h1zζ : 1 - starRingEnd ℂ ζ * z ≠ 0 := by
      intro h0
      have h1 : 1 - ‖z‖ ≤ ‖1 - starRingEnd ℂ ζ * z‖ := by
        rw [mul_comm]
        exact norm_one_sub_mul_ge hz_norm (by simpa [Complex.norm_conj] using hζ_norm)
      rw [h0, norm_zero] at h1
      linarith
    have hζz' : ζ - z ≠ 0 := sub_ne_zero.mpr (by simpa using hζz)
    have hsq : ((‖ζ‖ : ℂ) ^ 2) = starRingEnd ℂ ζ * ζ := by
      rw [← Complex.ofReal_pow, starRingEnd_mul_self_eq_sq_norm]
    rw [hsq]
    field_simp [h1zζ, hζz']
    ring
  rw [canonicalSol, integral_congr_ae hae,
    integral_sub hint1 hint2, mul_sub, bergmanProj_cauchyTransform_eq hu_meas hu_bdd hz,
    cauchyTransform]

/-! ### Part 2: Differentiability and dbar (canonicalSol u) = u -/

lemma dbar_congr {f g : ℂ → ℂ} {z : ℂ} (hfg : f =ᶠ[𝓝 z] g) :
    (DifferentiableAt ℝ f z ↔ DifferentiableAt ℝ g z) ∧ dbar f z = dbar g z := by
  constructor
  · exact hfg.differentiableAt_iff
  · simp only [dbar, hfg.fderiv_eq]

lemma dbar_sub {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun w => f w - g w) z = dbar f z - dbar g z := by
  simp only [dbar]
  have h1 : fderiv ℝ (fun w => f w - g w) z = fderiv ℝ f z - fderiv ℝ g z :=
    (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  rw [h1]
  simp only [sub_apply]
  ring

lemma dbar_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dbar (fun w => f w + g w) z = dbar f z + dbar g z := by
  simp only [dbar]
  have h1 : fderiv ℝ (fun w => f w + g w) z = fderiv ℝ f z + fderiv ℝ g z :=
    (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  rw [h1]
  simp only [add_apply]
  ring

lemma dbar_const_mul {c : ℂ} {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbar (fun w => c * f w) z = c * dbar f z := by
  simp only [dbar]
  have h1 : fderiv ℝ (fun w => c * f w) z = (c • fderiv ℝ f z) := by
    have h := (ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ |>.hasFDerivAt.comp z hf.hasFDerivAt
    exact h.fderiv
  rw [h1]
  simp only [smul_apply, smul_eq_mul]
  ring

lemma dbar_eq_zero_of_differentiableAt_complex {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    DifferentiableAt ℝ f z ∧ dbar f z = 0 := by
  refine ⟨hf.restrictScalars ℝ, ?_⟩
  have hcr := (differentiableAt_complex_iff_differentiableAt_real.mp hf).2
  simp only [dbar, hcr, smul_eq_mul]
  have hI : Complex.I * (Complex.I * fderiv ℝ f z 1) = -fderiv ℝ f z 1 := by
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  rw [hI, add_neg_cancel, mul_zero]

lemma differentiableAt_bergmanProj_cauchyTransform {u : ℂ → ℂ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Metric.ball (0 : ℂ) 1)))
    {M : ℝ} (hu_bdd : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖u ζ‖ ≤ M)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableAt ℝ (bergmanProj (cauchyTransform u)) z₀ ∧
      dbar (bergmanProj (cauchyTransform u)) z₀ = 0 := by
  let B : ℂ → ℂ := fun z =>
    -(π : ℂ)⁻¹ * ∫ ξ in Metric.ball (0 : ℂ) 1,
      (starRingEnd ℂ ξ / (1 - starRingEnd ℂ ξ * z)) * u ξ ∂volume
  have hBeq : bergmanProj (cauchyTransform u) =ᶠ[𝓝 z₀] B := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz₀] with z hz
    exact bergmanProj_cauchyTransform_eq hu_meas hu_bdd hz
  have hBdiff : DifferentiableAt ℂ B z₀ := by
    have hz₀_norm : ‖z₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz₀
    set r : ℝ := (1 - ‖z₀‖) / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith
    set s : Set ℂ := Metric.ball z₀ r
    have hs : s ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hr_pos
    let F : ℂ → ℂ → ℂ := fun z ξ => (starRingEnd ℂ ξ / (1 - starRingEnd ℂ ξ * z)) * u ξ
    let F' : ℂ → ℂ → ℂ := fun z ξ => ((starRingEnd ℂ ξ) ^ 2 / (1 - starRingEnd ℂ ξ * z) ^ 2) * u ξ
    have hden_ge : ∀ z ∈ s, ∀ ξ ∈ Metric.ball (0 : ℂ) 1, r ≤ ‖1 - starRingEnd ℂ ξ * z‖ := by
      intro z hz ξ hξ
      have hξ_norm : ‖ξ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hξ
      have hz_norm : ‖z‖ < 1 - r := by
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have htri : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
          have := norm_add_le (z - z₀) z₀
          simpa [sub_add_cancel] using this
        have hr_eq : 1 - r = r + ‖z₀‖ := by dsimp [r]; ring
        linarith
      rw [mul_comm]
      have hge := norm_one_sub_mul_ge (a := z) (b := starRingEnd ℂ ξ) (by linarith)
        (by simpa [Complex.norm_conj] using hξ_norm)
      linarith
    have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
      refine Eventually.of_forall fun z => ?_
      have hm : Measurable (fun ξ : ℂ => starRingEnd ℂ ξ / (1 - starRingEnd ℂ ξ * z)) :=
        Complex.continuous_conj.measurable.div
          (measurable_const.sub (Complex.continuous_conj.measurable.mul measurable_const))
      exact hm.aestronglyMeasurable.mul hu_meas
    have hF_int : Integrable (F z₀) (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
      refine Integrable.mono'
        ((integrableOn_const (C := r⁻¹ * max M 0) (hs := measure_ball_lt_top.ne)))
        (hF_meas.self_of_nhds) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
      have hξ_norm : ‖ξ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hξ
      have hge := hden_ge z₀ (Metric.mem_ball_self hr_pos) ξ hξ
      rw [norm_mul, norm_div, Complex.norm_conj, div_eq_mul_inv]
      refine mul_le_mul ?_ ((hu_bdd ξ hξ).trans (le_max_left M 0)) (norm_nonneg _)
        (inv_nonneg.mpr hr_pos.le)
      simpa using mul_le_mul hξ_norm.le (inv_anti₀ hr_pos hge) (inv_nonneg.mpr (norm_nonneg _)) zero_le_one
    have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
      have hm : Measurable (fun ξ : ℂ => (starRingEnd ℂ ξ) ^ 2 / (1 - starRingEnd ℂ ξ * z₀) ^ 2) :=
        (Complex.continuous_conj.measurable.pow_const 2).div
          ((measurable_const.sub (Complex.continuous_conj.measurable.mul measurable_const)).pow_const 2)
      exact hm.aestronglyMeasurable.mul hu_meas
    have h_bound : ∀ᵐ ξ ∂(volume.restrict (Metric.ball (0 : ℂ) 1)),
        ∀ z ∈ s, ‖F' z ξ‖ ≤ (r ^ 2)⁻¹ * max M 0 := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ z hz
      have hξ_norm : ‖ξ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hξ
      have hge := hden_ge z hz ξ hξ
      rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_conj, div_eq_mul_inv]
      refine mul_le_mul ?_ ((hu_bdd ξ hξ).trans (le_max_left M 0)) (norm_nonneg _)
        (inv_nonneg.mpr (sq_nonneg r))
      have h1 : ‖ξ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ξ, hξ_norm]
      have h2 : (‖1 - starRingEnd ℂ ξ * z‖ ^ 2)⁻¹ ≤ (r ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hr_pos) (by nlinarith)
      nlinarith [inv_nonneg.mpr (sq_nonneg ‖1 - starRingEnd ℂ ξ * z‖)]
    have hbound_int : Integrable (fun _ : ℂ => (r ^ 2)⁻¹ * max M 0)
        (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
      integrableOn_const (C := (r ^ 2)⁻¹ * max M 0) (hs := measure_ball_lt_top.ne)
    have h_diff : ∀ᵐ ξ ∂(volume.restrict (Metric.ball (0 : ℂ) 1)),
        ∀ z ∈ s, HasDerivAt (F · ξ) (F' z ξ) z := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ z hz
      have hne : 1 - starRingEnd ℂ ξ * z ≠ 0 := by
        intro h0
        have := hden_ge z hz ξ hξ
        rw [h0, norm_zero] at this
        linarith
      have hden : HasDerivAt (fun w : ℂ => 1 - starRingEnd ℂ ξ * w) (-starRingEnd ℂ ξ) z := by
        simpa [sub_eq_add_neg] using
          ((hasDerivAt_id z).const_mul (starRingEnd ℂ ξ)).neg.const_add (1 : ℂ)
      have hnum : HasDerivAt (fun _ : ℂ => starRingEnd ℂ ξ) 0 z := hasDerivAt_const z _
      have hq := (hnum.div hden hne).mul_const (u ξ)
      refine hq.congr_deriv ?_
      dsimp [F']
      field_simp [hne]
      ring
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
      h_bound hbound_int h_diff).2
    exact (hd.const_mul (-(π : ℂ)⁻¹)).differentiableAt
  have hBres := dbar_eq_zero_of_differentiableAt_complex hBdiff
  exact ⟨(dbar_congr hBeq).1.mpr hBres.1, (dbar_congr hBeq).2.trans hBres.2⟩

noncomputable def hermiteCutoff (t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else if 1 ≤ t then 0 else 1 - 3 * t ^ 2 + 2 * t ^ 3

noncomputable def hermiteCutoffDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else -6 * t + 6 * t ^ 2

lemma hermiteCutoff_of_le_zero {t : ℝ} (ht : t ≤ 0) : hermiteCutoff t = 1 := by
  simp [hermiteCutoff, ht]

lemma hermiteCutoff_of_one_le {t : ℝ} (ht : 1 ≤ t) : hermiteCutoff t = 0 := by
  have hnot : ¬ (t ≤ 0) := by linarith
  simp [hermiteCutoff, hnot, ht]

lemma hermiteCutoff_range {t : ℝ} : 0 ≤ hermiteCutoff t ∧ hermiteCutoff t ≤ 1 := by
  by_cases ht0 : t ≤ 0
  · simp [hermiteCutoff_of_le_zero ht0]
  · by_cases ht1 : 1 ≤ t
    · simp [hermiteCutoff_of_one_le ht1]
    · have hpos : 0 < t := lt_of_not_ge ht0
      have hlt : t < 1 := lt_of_not_ge ht1
      simp only [hermiteCutoff, ht0, ↓reduceIte, ht1]
      have h1 : 1 - 3 * t ^ 2 + 2 * t ^ 3 = (1 - t) ^ 2 * (1 + 2 * t) := by ring
      have h2 : 1 - (1 - 3 * t ^ 2 + 2 * t ^ 3) = t ^ 2 * (3 - 2 * t) := by ring
      constructor <;> nlinarith [sq_nonneg (1 - t), sq_nonneg t]

lemma hasDerivAt_hermiteCutoff (t : ℝ) :
    HasDerivAt hermiteCutoff (hermiteCutoffDeriv t) t := by
  by_cases ht0 : t < 0
  · have hev : hermiteCutoff =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht0] with s hs
      exact hermiteCutoff_of_le_zero hs.le
    have h0 : hermiteCutoffDeriv t = 0 := by simp [hermiteCutoffDeriv, ht0.le]
    rw [h0]
    exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
  · by_cases ht1 : 1 < t
    · have hev : hermiteCutoff =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht1] with s hs
        exact hermiteCutoff_of_one_le hs.le
      have h0 : hermiteCutoffDeriv t = 0 := by
        have hnot : ¬ (t ≤ 0) := by linarith
        simp [hermiteCutoffDeriv, hnot, ht1.le]
      rw [h0]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · by_cases hteq0 : t = 0
      · subst hteq0
        have h0 : hermiteCutoffDeriv 0 = 0 := by simp [hermiteCutoffDeriv]
        rw [h0, hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
        intro c hc
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
          (lt_min one_pos (div_pos hc (by norm_num : (0 : ℝ) < 5)))] with s hs
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
        have hs1 : |s| < 1 := hs.trans_le (min_le_left _ _)
        have hsc : |s| < c / 5 := hs.trans_le (min_le_right _ _)
        simp only [sub_zero, hermiteCutoff_of_le_zero le_rfl, smul_zero]
        by_cases hs_le : s ≤ 0
        · simp [hermiteCutoff_of_le_zero hs_le]
          positivity
        · have hs_pos : 0 < s := lt_of_not_ge hs_le
          have hs_lt1 : s < 1 := (le_abs_self s).trans_lt hs1
          have hnot1 : ¬ (1 ≤ s) := by linarith
          simp only [hermiteCutoff, hs_le, ↓reduceIte, hnot1, Real.norm_eq_abs]
          have hval : 1 - 3 * s ^ 2 + 2 * s ^ 3 - 1 = s ^ 2 * (-3 + 2 * s) := by ring
          rw [hval, abs_mul, abs_pow, abs_of_pos hs_pos]
          have hbd : |-3 + 2 * s| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
          have hsc' : s < c / 5 := by rwa [abs_of_pos hs_pos] at hsc
          calc
            s ^ 2 * |-3 + 2 * s| ≤ s ^ 2 * 5 := mul_le_mul_of_nonneg_left hbd (sq_nonneg s)
            _ = (5 * s) * s := by ring
            _ ≤ c * s := mul_le_mul_of_nonneg_right (by linarith) hs_pos.le
      · by_cases hteq1 : t = 1
        · subst hteq1
          have h0 : hermiteCutoffDeriv 1 = 0 := by simp [hermiteCutoffDeriv]
          rw [h0, hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
          intro c hc
          filter_upwards [Metric.ball_mem_nhds (1 : ℝ)
            (lt_min one_pos (div_pos hc (by norm_num : (0 : ℝ) < 5)))] with s hs
          rw [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs] at hs
          have hs1 : |s - 1| < 1 := hs.trans_le (min_le_left _ _)
          have hsc : |s - 1| < c / 5 := hs.trans_le (min_le_right _ _)
          simp only [sub_zero, hermiteCutoff_of_one_le le_rfl, smul_zero]
          by_cases hs_ge : 1 ≤ s
          · simp [hermiteCutoff_of_one_le hs_ge]
            positivity
          · have hs_lt1 : s < 1 := lt_of_not_ge hs_ge
            have hs_pos : 0 < s := by linarith [abs_lt.mp hs1]
            have hnot0 : ¬ (s ≤ 0) := by linarith
            simp only [hermiteCutoff, hnot0, ↓reduceIte, hs_ge, Real.norm_eq_abs]
            have hval : 1 - 3 * s ^ 2 + 2 * s ^ 3 = (s - 1) ^ 2 * (2 * s + 1) := by ring
            rw [hval, abs_mul, abs_pow]
            have hbd : |2 * s + 1| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
            calc
              |s - 1| ^ 2 * |2 * s + 1| ≤ |s - 1| ^ 2 * 5 := mul_le_mul_of_nonneg_left hbd (sq_nonneg _)
              _ = (5 * |s - 1|) * |s - 1| := by ring
              _ ≤ c * |s - 1| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        · have ht_pos : 0 < t := lt_of_le_of_ne (le_of_not_gt ht0) (Ne.symm hteq0)
          have ht_lt1 : t < 1 := lt_of_le_of_ne (le_of_not_gt ht1) hteq1
          have hev : hermiteCutoff =ᶠ[𝓝 t] fun s : ℝ => 1 - 3 * s ^ 2 + 2 * s ^ 3 := by
            filter_upwards [Ioo_mem_nhds ht_pos ht_lt1] with s hs
            have h1 : ¬ (s ≤ 0) := by linarith [hs.1]
            have h2 : ¬ (1 ≤ s) := by linarith [hs.2]
            simp [hermiteCutoff, h1, h2]
          have hnot0 : ¬ (t ≤ 0) := by linarith
          have hnot1 : ¬ (1 ≤ t) := by linarith
          simp only [hermiteCutoffDeriv, hnot0, ↓reduceIte, hnot1]
          have hd : HasDerivAt (fun s : ℝ => 1 - 3 * s ^ 2 + 2 * s ^ 3) (-6 * t + 6 * t ^ 2) t := by
            have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t 1
            have h2 : HasDerivAt (fun s : ℝ => 3 * s ^ 2) (3 * (2 * t ^ 1)) t := by
              simpa using (hasDerivAt_pow 2 t).const_mul 3
            have h3 : HasDerivAt (fun s : ℝ => 2 * s ^ 3) (2 * (3 * t ^ 2)) t := by
              simpa using (hasDerivAt_pow 3 t).const_mul 2
            exact ((h1.sub h2).add h3).congr_deriv (by ring)
          exact hd.congr_of_eventuallyEq hev

lemma continuous_hermiteCutoffDeriv : Continuous hermiteCutoffDeriv := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht0 : t < 0
  · refine ContinuousAt.congr (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) t) ?_
    filter_upwards [Iio_mem_nhds ht0] with s hs
    rw [mem_Iio] at hs
    simp [hermiteCutoffDeriv, hs.le]
  · by_cases ht1 : 1 < t
    · refine ContinuousAt.congr (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) t) ?_
      filter_upwards [Ioi_mem_nhds ht1] with s hs
      rw [mem_Ioi] at hs
      have hnot : ¬ (s ≤ 0) := by linarith
      simp [hermiteCutoffDeriv, hnot, hs.le]
    · by_cases hteq0 : t = 0
      · subst hteq0
        have h0 : hermiteCutoffDeriv 0 = 0 := by simp [hermiteCutoffDeriv]
        rw [ContinuousAt, h0, Metric.tendsto_nhds_nhds]
        intro ε hε
        refine ⟨min 1 (ε / 12), lt_min one_pos (div_pos hε (by norm_num)), fun {s} hs => ?_⟩
        rw [Real.dist_eq, sub_zero] at hs ⊢
        have hs1 : |s| < 1 := hs.trans_le (min_le_left _ _)
        have hse : |s| < ε / 12 := hs.trans_le (min_le_right _ _)
        by_cases hs_le : s ≤ 0
        · simp [hermiteCutoffDeriv, hs_le, hε]
        · by_cases hs_ge : 1 ≤ s
          · simp [hermiteCutoffDeriv, hs_le, hs_ge, hε]
          · simp only [hermiteCutoffDeriv, hs_le, ↓reduceIte, hs_ge]
            have hlt1 : s < 1 := lt_of_not_ge hs_ge
            calc
              |-6 * s + 6 * s ^ 2| ≤ 6 * |s| + 6 * |s| ^ 2 := by
                  have habs := abs_add_le (-6 * s) (6 * s ^ 2)
                  rw [abs_mul, abs_mul, abs_pow, show |(-6 : ℝ)| = 6 by norm_num,
                    show |(6 : ℝ)| = 6 by norm_num] at habs
                  exact habs
              _ ≤ 6 * |s| + 6 * |s| := by
                  gcongr
                  nlinarith [abs_nonneg s, hs1]
              _ = 12 * |s| := by ring
              _ < ε := by linarith
      · by_cases hteq1 : t = 1
        · subst hteq1
          have h0 : hermiteCutoffDeriv 1 = 0 := by simp [hermiteCutoffDeriv]
          rw [ContinuousAt, h0, Metric.tendsto_nhds_nhds]
          intro ε hε
          refine ⟨min 1 (ε / 18), lt_min one_pos (div_pos hε (by norm_num)), fun {s} hs => ?_⟩
          rw [Real.dist_eq] at hs
          rw [Real.dist_eq, sub_zero]
          have hs1 : |s - 1| < 1 := hs.trans_le (min_le_left _ _)
          have hse : |s - 1| < ε / 18 := hs.trans_le (min_le_right _ _)
          by_cases hs_le : s ≤ 0
          · simp [hermiteCutoffDeriv, hs_le, hε]
          · by_cases hs_ge : 1 ≤ s
            · simp [hermiteCutoffDeriv, hs_le, hs_ge, hε]
            · simp only [hermiteCutoffDeriv, hs_le, ↓reduceIte, hs_ge]
              have hval' : -6 * s + 6 * s ^ 2 = 6 * (s - 1) * s := by ring
              rw [hval']
              have hlt1 : s < 1 := lt_of_not_ge hs_ge
              have hpos : 0 < s := lt_of_not_ge hs_le
              rw [abs_mul, abs_mul, show |(6 : ℝ)| = 6 by norm_num, abs_of_pos hpos]
              calc
                6 * |s - 1| * s ≤ 6 * |s - 1| * 1 := by gcongr
                _ < ε := by linarith
        · have ht_pos : 0 < t := lt_of_le_of_ne (le_of_not_gt ht0) (Ne.symm hteq0)
          have ht_lt1 : t < 1 := lt_of_le_of_ne (le_of_not_gt ht1) hteq1
          refine ContinuousAt.congr (by fun_prop : ContinuousAt (fun s : ℝ => -6 * s + 6 * s ^ 2) t) ?_
          filter_upwards [Ioo_mem_nhds ht_pos ht_lt1] with s hs
          have h1 : ¬ (s ≤ 0) := by linarith [hs.1]
          have h2 : ¬ (1 ≤ s) := by linarith [hs.2]
          simp [hermiteCutoffDeriv, h1, h2]

lemma contDiff_hermiteCutoff : ContDiff ℝ 1 hermiteCutoff := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_hermiteCutoff t).differentiableAt, ?_⟩
  have hderiv : deriv hermiteCutoff = hermiteCutoffDeriv :=
    funext fun t => (hasDerivAt_hermiteCutoff t).deriv
  rw [hderiv]
  exact continuous_hermiteCutoffDeriv

lemma pompeiu_zero {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) {R' : ℝ} (hR' : 0 < R')
    (hg_supp : ∀ w : ℂ, R' ≤ ‖w‖ → g w = 0) :
    -(π : ℂ)⁻¹ * ∫ w : ℂ, dbar g w / w ∂volume = g 0 := by
  have hg_cont : Continuous g := hg.continuous
  have hf_cont : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hdbar_cont : Continuous (dbar g) := by
    have hdbar_eq : dbar g = fun w =>
        (2 : ℂ)⁻¹ * (fderiv ℝ g w 1 + Complex.I * fderiv ℝ g w Complex.I) := rfl
    rw [hdbar_eq]
    refine continuous_const.mul ((hf_cont.clm_apply continuous_const).add
      (continuous_const.mul (hf_cont.clm_apply continuous_const)))
  have hdbar_supp : ∀ w : ℂ, R' < ‖w‖ → dbar g w = 0 := by
    intro w hw
    have hev : g =ᶠ[𝓝 w] 0 := by
      have hopen : IsOpen {z : ℂ | R' < ‖z‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hw] with z hz
      exact hg_supp z hz.le
    have hfd : fderiv ℝ g w = 0 := by
      rw [hev.fderiv_eq]
      simp
    simp [dbar, hfd]
  obtain ⟨K, hK_pos, hK⟩ : ∃ K : ℝ, 0 < K ∧ ∀ w : ℂ, ‖dbar g w‖ ≤ K := by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R').exists_bound_of_continuousOn
      hdbar_cont.continuousOn
    refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun w => ?_⟩
    by_cases hw : ‖w‖ ≤ R'
    · exact (hC w (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)).trans (le_max_left C 1)
    · rw [hdbar_supp w (lt_of_not_ge hw), norm_zero]
      exact (lt_of_lt_of_le zero_lt_one (le_max_right C 1)).le
  have hint_all : Integrable (fun w : ℂ => dbar g w / w) volume := by
    have hsplit : (∫⁻ w : ℂ, ‖dbar g w / w‖ₑ ∂volume) < ⊤ := by
      have hmono : ∀ w : ℂ, ‖dbar g w / w‖ₑ ≤
          (Metric.ball (0 : ℂ) (R' + 1)).indicator (fun z => ENNReal.ofReal K * ‖‖z‖⁻¹‖ₑ) w := by
        intro w
        by_cases hw : w ∈ Metric.ball (0 : ℂ) (R' + 1)
        · rw [indicator_of_mem hw, ← enorm_norm, norm_div, div_eq_mul_inv,
            Real.enorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _))),
            ENNReal.ofReal_mul (norm_nonneg _)]
          refine mul_le_mul (ENNReal.ofReal_le_ofReal (hK w)) ?_ zero_le zero_le
          rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w))]
        · have hw' : R' < ‖w‖ := by
            rw [Metric.mem_ball, dist_zero_right, not_lt] at hw
            linarith
          rw [indicator_of_notMem hw, hdbar_supp w hw', zero_div, enorm_zero]
      calc
        ∫⁻ w : ℂ, ‖dbar g w / w‖ₑ ∂volume
          ≤ ∫⁻ w : ℂ, (Metric.ball (0 : ℂ) (R' + 1)).indicator
              (fun z => ENNReal.ofReal K * ‖‖z‖⁻¹‖ₑ) w ∂volume := lintegral_mono hmono
        _ = ENNReal.ofReal K * ∫⁻ w in Metric.ball (0 : ℂ) (R' + 1), ‖‖w‖⁻¹‖ₑ ∂volume := by
            rw [lintegral_indicator measurableSet_ball, lintegral_const_mul _ (by measurability)]
        _ < ⊤ := by
            refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
            rw [lintegral_norm_inv_ball (by linarith)]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hm : Measurable (fun w : ℂ => dbar g w / w) :=
      hdbar_cont.measurable.div measurable_id
    exact ⟨hm.aestronglyMeasurable, hsplit⟩
  have heq_ball : (∫ w : ℂ, dbar g w / w ∂volume) =
      ∫ w in Metric.ball (0 : ℂ) (R' + 1), dbar g w / w ∂volume := by
    rw [← integral_indicator measurableSet_ball]
    congr 1
    ext w
    by_cases hw : w ∈ Metric.ball (0 : ℂ) (R' + 1)
    · simp [indicator_of_mem hw]
    · have hw' : R' < ‖w‖ := by
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hw
        linarith
      simp [indicator_of_notMem hw, hdbar_supp w hw']
  rw [heq_ball, integral_ball_polar (by linarith : 0 < R' + 1) hint_all.integrableOn]
  let e : ℝ → ℂ := fun θ => circleMap (0 : ℂ) 1 θ
  have he_eq : ∀ θ : ℝ, e θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    intro θ
    simp [e, circleMap, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have he_smul : ∀ θ : ℝ, e θ = Real.cos θ • (1 : ℂ) + Real.sin θ • Complex.I := by
    intro θ
    rw [he_eq θ, Complex.real_smul, Complex.real_smul, mul_one]
  have hIe_smul : ∀ θ : ℝ, Complex.I * e θ = (-Real.sin θ) • (1 : ℂ) + Real.cos θ • Complex.I := by
    intro θ
    rw [he_eq θ, Complex.real_smul, Complex.real_smul]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  have hcircle_mul : ∀ r θ : ℝ, circleMap (0 : ℂ) r θ = (r : ℂ) * e θ := by
    intro r θ
    simp [e, circleMap]
  have hderiv_r : ∀ r θ : ℝ,
      HasDerivAt (fun t : ℝ => g (circleMap (0 : ℂ) t θ))
        (fderiv ℝ g (circleMap (0 : ℂ) r θ) (e θ)) r := by
    intro r θ
    have h1 : HasDerivAt (fun t : ℝ => circleMap (0 : ℂ) t θ) (e θ) r := by
      simp_rw [hcircle_mul]
      simpa using (hasDerivAt_id' r).ofReal_comp.mul_const (e θ)
    exact (hg.differentiable one_ne_zero (circleMap (0 : ℂ) r θ)).hasFDerivAt.comp_hasDerivAt r h1
  have hderiv_θ : ∀ r θ : ℝ,
      HasDerivAt (fun φ : ℝ => g (circleMap (0 : ℂ) r φ))
        ((r : ℂ) * fderiv ℝ g (circleMap (0 : ℂ) r θ) (Complex.I * e θ)) θ := by
    intro r θ
    have h1 : HasDerivAt (fun φ : ℝ => circleMap (0 : ℂ) r φ) (r • (Complex.I * e θ)) θ := by
      convert hasDerivAt_circleMap 0 r θ using 1
      rw [hcircle_mul, Complex.real_smul]
      ring
    have h2 := (hg.differentiable one_ne_zero (circleMap (0 : ℂ) r θ)).hasFDerivAt.comp_hasDerivAt θ h1
    rw [map_smul, Complex.real_smul] at h2
    exact h2
  have htheta_zero : ∀ r : ℝ, 0 < r →
      (∫ θ in (-π)..π, fderiv ℝ g (circleMap (0 : ℂ) r θ) (Complex.I * e θ)) = 0 := by
    intro r hr
    have hint_θ : IntervalIntegrable
        (fun θ => (r : ℂ) * fderiv ℝ g (circleMap (0 : ℂ) r θ) (Complex.I * e θ)) volume (-π) π := by
      refine Continuous.intervalIntegrable ?_ (-π) π
      refine continuous_const.mul ((hf_cont.comp (continuous_circleMap 0 r)).clm_apply ?_)
      exact continuous_const.mul (continuous_circleMap 0 1)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => hderiv_θ r θ) hint_θ
    have hper_π : circleMap (0 : ℂ) r π = circleMap (0 : ℂ) r (-π) := by
      have h := periodic_circleMap (0 : ℂ) r (-π)
      have h1 : -π + 2 * π = π := by ring
      rw [h1] at h
      exact h
    rw [hper_π, sub_self, intervalIntegral.integral_const_mul] at hftc
    exact (mul_eq_zero.mp hftc).resolve_left (Complex.ofReal_ne_zero.mpr hr.ne')
  have hpt : ∀ r θ : ℝ, 0 < r →
      (r : ℂ) * (dbar g (circleMap (0 : ℂ) r θ) / circleMap (0 : ℂ) r θ) =
        (2 : ℂ)⁻¹ * (fderiv ℝ g (circleMap (0 : ℂ) r θ) (e θ) +
          Complex.I * fderiv ℝ g (circleMap (0 : ℂ) r θ) (Complex.I * e θ)) := by
    intro r θ hr
    set w := circleMap (0 : ℂ) r θ
    have he_inv : (e θ)⁻¹ = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
      apply inv_eq_of_mul_eq_one_right
      rw [he_eq]
      have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq θ
      linear_combination hcs - Complex.I_sq * (Real.sin θ : ℂ) ^ 2
    have hL1 : fderiv ℝ g w (e θ) =
        (Real.cos θ : ℂ) * fderiv ℝ g w 1 + (Real.sin θ : ℂ) * fderiv ℝ g w Complex.I := by
      rw [he_smul, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    have hL2 : fderiv ℝ g w (Complex.I * e θ) =
        -(Real.sin θ : ℂ) * fderiv ℝ g w 1 + (Real.cos θ : ℂ) * fderiv ℝ g w Complex.I := by
      rw [hIe_smul, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
      push_cast
      ring
    have hw_eq : (r : ℂ) * (dbar g w / w) = dbar g w * (e θ)⁻¹ := by
      rw [show w = (r : ℂ) * e θ from hcircle_mul r θ]
      field_simp [Complex.ofReal_ne_zero.mpr hr.ne',
        show e θ ≠ 0 from by simp [e, circleMap, Complex.exp_ne_zero]]
    rw [hw_eq, dbar, he_inv, hL1, hL2]
    ring_nf
    simp [Complex.I_sq]
    ring
  let H : ℝ → ℂ := fun r =>
    (r : ℂ) * ∫ θ in (-π)..π, dbar g (circleMap (0 : ℂ) r θ) / circleMap (0 : ℂ) r θ
  have hH_eq : ∀ r : ℝ, 0 < r →
      H r = (2 : ℂ)⁻¹ * ∫ θ in (-π)..π, fderiv ℝ g (circleMap (0 : ℂ) r θ) (e θ) := by
    intro r hr
    dsimp [H]
    rw [← intervalIntegral.integral_const_mul]
    have h1 : IntervalIntegrable (fun θ => fderiv ℝ g (circleMap (0 : ℂ) r θ) (e θ)) volume (-π) π :=
      ((hf_cont.comp (continuous_circleMap 0 r)).clm_apply (continuous_circleMap 0 1)).intervalIntegrable _ _
    have h2 : IntervalIntegrable
        (fun θ => Complex.I * fderiv ℝ g (circleMap (0 : ℂ) r θ) (Complex.I * e θ)) volume (-π) π :=
      (continuous_const.mul ((hf_cont.comp (continuous_circleMap 0 r)).clm_apply
        (continuous_const.mul (continuous_circleMap 0 1)))).intervalIntegrable _ _
    have hcongr : ∀ θ : ℝ,
        (r : ℂ) * (dbar g (circleMap (0 : ℂ) r θ) / circleMap (0 : ℂ) r θ) =
          (2 : ℂ)⁻¹ * fderiv ℝ g (circleMap (0 : ℂ) r θ) (e θ) +
            (2 : ℂ)⁻¹ * (Complex.I * fderiv ℝ g (circleMap (0 : ℂ) r θ) (Complex.I * e θ)) := by
      intro θ
      rw [hpt r θ hr]
      ring
    simp_rw [hcongr]
    rw [intervalIntegral.integral_add (h1.const_mul _) (h2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, htheta_zero r hr, mul_zero, mul_zero, add_zero]
  have hH_norm : ∀ r : ℝ, 0 < r → ‖H r‖ ≤ 2 * π * K := by
    intro r hr
    dsimp [H]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    have hle : ∀ θ ∈ uIoc (-π) π,
        ‖dbar g (circleMap (0 : ℂ) r θ) / circleMap (0 : ℂ) r θ‖ ≤ K / r := by
      intro θ _
      rw [norm_div, norm_circleMap_zero', abs_of_pos hr]
      exact div_le_div_of_nonneg_right (hK _) hr.le
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const hle
    calc r * ‖∫ θ in (-π)..π, dbar g (circleMap (0 : ℂ) r θ) / circleMap (0 : ℂ) r θ‖
        ≤ r * (K / r * |π - (-π)|) := mul_le_mul_of_nonneg_left hnorm_le hr.le
      _ = 2 * π * K := by
          rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity : 0 < 2 * π)]
          field_simp [hr.ne']
  let eps : ℕ → ℝ := fun n => (R' + 1) / ((n : ℝ) + 2)
  have heps_pos : ∀ n : ℕ, 0 < eps n := fun n => by dsimp [eps]; positivity
  have heps_lt : ∀ n : ℕ, eps n < R' + 1 := fun n => by
    dsimp [eps]
    have h1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith
    exact div_lt_self (by linarith) h1
  have heps_lim : Filter.Tendsto eps Filter.atTop (𝓝 0) := by
    dsimp [eps]
    exact tendsto_const_nhds.div_atTop
      (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have htrunc_eq : ∀ n : ℕ,
      (∫ r in Ioc (eps n) (R' + 1), H r ∂volume) =
        -(2 : ℂ)⁻¹ * ∫ θ in (-π)..π, g (circleMap (0 : ℂ) (eps n) θ) := by
    intro n
    have hle : eps n ≤ R' + 1 := (heps_lt n).le
    have hcongr : Set.EqOn H
        (fun r => (2 : ℂ)⁻¹ * ∫ θ in (-π)..π, fderiv ℝ g (circleMap (0 : ℂ) r θ) (e θ))
        (Ioc (eps n) (R' + 1)) := by
      intro r hr
      exact hH_eq r (lt_of_lt_of_le (heps_pos n) hr.1.le)
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
      ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hle]
    have hpi_le : (-π : ℝ) ≤ π := by linarith [Real.pi_pos]
    simp_rw [intervalIntegral.integral_of_le hpi_le]
    have hcont_prod : ContinuousOn
        (fun p : ℝ × ℝ => fderiv ℝ g (circleMap (0 : ℂ) p.1 p.2) (e p.2))
        (Icc (eps n) (R' + 1) ×ˢ Icc (-π) π) := by
      refine Continuous.continuousOn ?_
      refine (hf_cont.comp ?_).clm_apply ((continuous_circleMap 0 1).comp continuous_snd)
      simp_rw [hcircle_mul]
      exact (continuous_ofReal.comp continuous_fst).mul ((continuous_circleMap 0 1).comp continuous_snd)
    have hint_prod : Integrable (Function.uncurry fun r θ => fderiv ℝ g (circleMap (0 : ℂ) r θ) (e θ))
        ((volume.restrict (Ioc (eps n) (R' + 1))).prod (volume.restrict (Ioc (-π) π))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hcont_prod' : ContinuousOn
          (Function.uncurry fun r θ => fderiv ℝ g (circleMap (0 : ℂ) r θ) (e θ))
          (Icc (eps n, -π) (R' + 1, π)) := by
        rw [Icc_prod_eq]
        exact hcont_prod
      exact hcont_prod'.integrableOn_Icc.mono_set
        (by rw [Icc_prod_eq]; exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [integral_integral_swap hint_prod]
    have hinner : ∀ θ : ℝ,
        (∫ r in Ioc (eps n) (R' + 1), fderiv ℝ g (circleMap (0 : ℂ) r θ) (e θ) ∂volume) =
          -g (circleMap (0 : ℂ) (eps n) θ) := by
      intro θ
      rw [← intervalIntegral.integral_of_le hle]
      have hcont_r : Continuous (fun r : ℝ => fderiv ℝ g (circleMap (0 : ℂ) r θ) (e θ)) := by
        refine (hf_cont.comp ?_).clm_apply continuous_const
        simp_rw [hcircle_mul]
        exact (continuous_ofReal.comp continuous_id).mul continuous_const
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hderiv_r r θ)
        (hcont_r.intervalIntegrable _ _)]
      have hgR : g (circleMap (0 : ℂ) (R' + 1) θ) = 0 := by
        apply hg_supp
        rw [norm_circleMap_zero', abs_of_pos (by linarith)]
        linarith
      rw [hgR, zero_sub]
    simp_rw [hinner, integral_neg]
    ring
  have hLHS_lim : Filter.Tendsto (fun n : ℕ => ∫ r in Ioc (eps n) (R' + 1), H r ∂volume)
      Filter.atTop (𝓝 (∫ r in Ioo (0 : ℝ) (R' + 1), H r ∂volume)) := by
    have hIoc_eq : (∫ r in Ioo (0 : ℝ) (R' + 1), H r ∂volume) =
        ∫ r in Ioc (0 : ℝ) (R' + 1), H r ∂volume := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rw [hIoc_eq]
    have hH_meas : AEStronglyMeasurable H (volume.restrict (Ioc (0 : ℝ) (R' + 1))) := by
      have hcongr : Set.EqOn H
          (fun r => (2 : ℂ)⁻¹ * ∫ θ in (-π)..π, fderiv ℝ g (circleMap (0 : ℂ) r θ) (e θ))
          (Ioc (0 : ℝ) (R' + 1)) := fun r hr => hH_eq r hr.1
      rw [aestronglyMeasurable_congr (ae_restrict_of_forall_mem measurableSet_Ioc hcongr)]
      refine Continuous.aestronglyMeasurable ?_
      refine continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun r θ => fderiv ℝ g (circleMap (0 : ℂ) r θ) (e θ)) ?_ (-π) π)
      refine (hf_cont.comp ?_).clm_apply ((continuous_circleMap 0 1).comp continuous_snd)
      simp_rw [hcircle_mul]
      exact (continuous_ofReal.comp continuous_fst).mul ((continuous_circleMap 0 1).comp continuous_snd)
    have hrew : ∀ n : ℕ, (∫ r in Ioc (eps n) (R' + 1), H r ∂volume) =
        ∫ r in Ioc (0 : ℝ) (R' + 1), (Ioc (eps n) (R' + 1)).indicator H r ∂volume := by
      intro n
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1
      ext r
      by_cases h1 : r ∈ Ioc (eps n) (R' + 1)
      · have h2 : r ∈ Ioc (0 : ℝ) (R' + 1) := ⟨lt_of_lt_of_le (heps_pos n) h1.1.le, h1.2⟩
        simp [indicator_of_mem h1, indicator_of_mem h2]
      · by_cases h2 : r ∈ Ioc (0 : ℝ) (R' + 1)
        · simp [indicator_of_notMem h1, indicator_of_mem h2]
        · simp [indicator_of_notMem h1, indicator_of_notMem h2]
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun _ => 2 * π * K) ?_ ?_ ?_ ?_
    · intro n
      exact hH_meas.indicator measurableSet_Ioc
    · exact integrableOn_const (C := 2 * π * K) (hs := by simp)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      by_cases hmem : r ∈ Ioc (eps n) (R' + 1)
      · rw [indicator_of_mem hmem]
        exact hH_norm r hr.1
      · rw [indicator_of_notMem hmem, norm_zero]
        positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hev : ∀ᶠ n in Filter.atTop, r ∈ Ioc (eps n) (R' + 1) := by
        filter_upwards [heps_lim.eventually (gt_mem_nhds hr.1)] with n hn
        exact ⟨hn, hr.2⟩
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => (indicator_of_mem hn H).symm)
  have hRHS_lim : Filter.Tendsto
      (fun n : ℕ => -(2 : ℂ)⁻¹ * ∫ θ in (-π)..π, g (circleMap (0 : ℂ) (eps n) θ))
      Filter.atTop (𝓝 (-(π : ℂ) * g 0)) := by
    obtain ⟨M_g, hM_g⟩ := (isCompact_closedBall (0 : ℂ) (R' + 1)).exists_bound_of_continuousOn
      hg_cont.continuousOn
    have hθ_lim : Filter.Tendsto (fun n : ℕ => ∫ θ in (-π)..π, g (circleMap (0 : ℂ) (eps n) θ))
        Filter.atTop (𝓝 (∫ _ in (-π)..π, g 0)) := by
      have hpi_le : (-π : ℝ) ≤ π := by linarith [Real.pi_pos]
      simp_rw [intervalIntegral.integral_of_le hpi_le]
      refine tendsto_integral_of_dominated_convergence (fun _ => max M_g 0) ?_ ?_ ?_ ?_
      · intro n
        exact (hg_cont.comp (continuous_circleMap 0 (eps n))).aestronglyMeasurable.restrict
      · exact integrableOn_const (C := max M_g 0) (hs := by simp)
      · intro n
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _
        have hmem : circleMap (0 : ℂ) (eps n) θ ∈ Metric.closedBall (0 : ℂ) (R' + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero', abs_of_pos (heps_pos n)]
          exact (heps_lt n).le
        exact (hM_g _ hmem).trans (le_max_left _ _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ _
        have hpt_lim : Filter.Tendsto (fun n : ℕ => circleMap (0 : ℂ) (eps n) θ) Filter.atTop (𝓝 0) := by
          simp_rw [hcircle_mul]
          simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp heps_lim).mul_const (e θ)
        exact hg_cont.continuousAt.tendsto.comp hpt_lim
    have hconst : (∫ _ in (-π)..π, g 0) = (2 * π : ℂ) * g 0 := by
      simp [intervalIntegral.integral_const, sub_neg_eq_add, two_mul, Complex.real_smul]
    rw [hconst] at hθ_lim
    convert hθ_lim.const_mul (-(2 : ℂ)⁻¹) using 2
    ring
  have heq_lim : (∫ r in Ioo (0 : ℝ) (R' + 1), H r ∂volume) = -(π : ℂ) * g 0 :=
    tendsto_nhds_unique hLHS_lim (hRHS_lim.congr fun n => (htrunc_eq n).symm)
  change -(π : ℂ)⁻¹ * (∫ r in Ioo (0 : ℝ) (R' + 1), H r ∂volume) = g 0
  rw [heq_lim]
  field_simp [Real.pi_ne_zero]

lemma differentiableAt_dbar_cauchyTransform {u : ℂ → ℂ}
    (hu_c1 : ContDiffOn ℝ 1 u (Metric.ball (0 : ℂ) 1))
    {M : ℝ} (hu_bdd : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖u ζ‖ ≤ M)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableAt ℝ (cauchyTransform u) z₀ ∧ dbar (cauchyTransform u) z₀ = u z₀ := by
  have hz₀_norm : ‖z₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz₀
  set R : ℝ := (‖z₀‖ + 1) / 2
  set r₁ : ℝ := (‖z₀‖ + R) / 2
  set r₀ : ℝ := (r₁ - ‖z₀‖) / 2
  have hz₀_r₁ : ‖z₀‖ < r₁ := by dsimp [r₁, R]; linarith
  have hr₁_R : r₁ < R := by dsimp [r₁, R]; linarith
  have hR_1 : R < 1 := by dsimp [R]; linarith
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hden_pos : 0 < R ^ 2 - r₁ ^ 2 := by nlinarith [norm_nonneg z₀, hz₀_r₁, hr₁_R]
  let χ : ℂ → ℝ := fun ζ => hermiteCutoff ((‖ζ‖ ^ 2 - r₁ ^ 2) / (R ^ 2 - r₁ ^ 2))
  have hχ_c1 : ContDiff ℝ 1 χ := by
    have hnsq : ContDiff ℝ 1 (fun ζ : ℂ => ‖ζ‖ ^ 2) := by
      have hre : ContDiff ℝ 1 (fun ζ : ℂ => ζ.re ^ 2 + ζ.im ^ 2) :=
        (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
      convert hre using 1
      ext ζ
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    exact contDiff_hermiteCutoff.comp ((hnsq.sub contDiff_const).div_const _)
  have hχ_one : ∀ ζ : ℂ, ‖ζ‖ ≤ r₁ → χ ζ = 1 := by
    intro ζ hζ
    dsimp [χ]
    apply hermiteCutoff_of_le_zero
    apply div_nonpos_of_nonpos_of_nonneg _ hden_pos.le
    nlinarith [norm_nonneg ζ]
  have hχ_zero : ∀ ζ : ℂ, R ≤ ‖ζ‖ → χ ζ = 0 := by
    intro ζ hζ
    dsimp [χ]
    apply hermiteCutoff_of_one_le
    rw [one_le_div hden_pos]
    nlinarith [norm_nonneg ζ, hz₀_r₁, norm_nonneg z₀]
  have hχ_range : ∀ ζ : ℂ, 0 ≤ χ ζ ∧ χ ζ ≤ 1 := fun _ => hermiteCutoff_range
  let v : ℂ → ℂ := fun ζ => if ζ ∈ Metric.ball (0 : ℂ) 1 then (χ ζ : ℂ) * u ζ else 0
  have hv_c1 : ContDiff ℝ 1 v := by
    rw [contDiff_iff_contDiffAt]
    intro ζ
    by_cases hζ : ζ ∈ Metric.ball (0 : ℂ) 1
    · have hev : v =ᶠ[𝓝 ζ] fun w => (χ w : ℂ) * u w := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hζ] with w hw
        dsimp [v]
        rw [if_pos hw]
      have hcu : ContDiffAt ℝ 1 (fun w => (χ w : ℂ) * u w) ζ := by
        have hχc : ContDiffAt ℝ 1 (fun w : ℂ => (χ w : ℂ)) ζ :=
          Complex.ofRealCLM.contDiff.contDiffAt.comp ζ (hχ_c1.contDiffAt)
        exact hχc.mul (hu_c1.contDiffAt (Metric.isOpen_ball.mem_nhds hζ))
      exact hcu.congr_of_eventuallyEq hev
    · have hζ_out : R < ‖ζ‖ := by
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hζ
        linarith
      have hev : v =ᶠ[𝓝 ζ] 0 := by
        have hopen : IsOpen {w : ℂ | R < ‖w‖} := isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds hζ_out] with w hw
        by_cases hw1 : w ∈ Metric.ball (0 : ℂ) 1
        · dsimp [v]
          rw [if_pos hw1, hχ_zero w hw.le, Complex.ofReal_zero, zero_mul]
        · dsimp [v]
          rw [if_neg hw1]
      exact (contDiffAt_const : ContDiffAt ℝ 1 (0 : ℂ → ℂ) ζ).congr_of_eventuallyEq hev
  have hv_supp : ∀ ζ : ℂ, R ≤ ‖ζ‖ → v ζ = 0 := by
    intro ζ hζ
    by_cases hζ1 : ζ ∈ Metric.ball (0 : ℂ) 1
    · dsimp [v]
      rw [if_pos hζ1, hχ_zero ζ hζ, Complex.ofReal_zero, zero_mul]
    · dsimp [v]
      rw [if_neg hζ1]
  have hv_eq_u : ∀ ζ : ℂ, ‖ζ‖ ≤ r₁ → v ζ = u ζ := by
    intro ζ hζ
    have hζ1 : ζ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    dsimp [v]
    rw [if_pos hζ1, hχ_one ζ hζ, Complex.ofReal_one, one_mul]
  have hu_meas : AEStronglyMeasurable u (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
    hu_c1.continuousOn.aestronglyMeasurable measurableSet_ball
  let w_out : ℂ → ℂ := fun z => -(π : ℂ)⁻¹ * ∫ ζ in Metric.ball (0 : ℂ) 1, (u ζ - v ζ) / (ζ - z) ∂volume
  let w_in : ℂ → ℂ := fun z => -(π : ℂ)⁻¹ * ∫ ζ : ℂ, v ζ / (ζ - z) ∂volume
  have hv_bdd : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖v ζ‖ ≤ max M 0 := by
    intro ζ hζ
    simp only [v, hζ, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hr := hχ_range ζ
    rw [abs_of_nonneg hr.1]
    calc χ ζ * ‖u ζ‖ ≤ 1 * max M 0 :=
        mul_le_mul hr.2 ((hu_bdd ζ hζ).trans (le_max_left M 0)) (norm_nonneg _) zero_le_one
      _ = max M 0 := one_mul _
  have hv_meas : AEStronglyMeasurable v volume := hv_c1.continuous.aestronglyMeasurable
  have hw_split : cauchyTransform u =ᶠ[𝓝 z₀] fun z => w_out z + w_in z := by
    refine Eventually.of_forall fun z => ?_
    have hint_u : IntegrableOn (fun ζ => u ζ / (ζ - z)) (Metric.ball (0 : ℂ) 1) volume :=
      integrableOn_u_div_sub hu_meas hu_bdd z
    have hint_v1 : IntegrableOn (fun ζ => v ζ / (ζ - z)) (Metric.ball (0 : ℂ) 1) volume :=
      integrableOn_u_div_sub hv_meas.restrict hv_bdd z
    have hv_ball : (∫ ζ : ℂ, v ζ / (ζ - z) ∂volume) =
        ∫ ζ in Metric.ball (0 : ℂ) 1, v ζ / (ζ - z) ∂volume := by
      rw [← integral_indicator measurableSet_ball]
      congr 1
      ext ζ
      by_cases hζ : ζ ∈ Metric.ball (0 : ℂ) 1
      · simp [indicator_of_mem hζ]
      · have hRζ : R ≤ ‖ζ‖ := by
          rw [Metric.mem_ball, dist_zero_right, not_lt] at hζ
          linarith
        simp [indicator_of_notMem hζ, hv_supp ζ hRζ]
    dsimp [cauchyTransform, w_out, w_in]
    rw [hv_ball]
    have hsub_int : (∫ ζ in Metric.ball (0 : ℂ) 1, (u ζ - v ζ) / (ζ - z) ∂volume) =
        (∫ ζ in Metric.ball (0 : ℂ) 1, u ζ / (ζ - z) ∂volume) -
          ∫ ζ in Metric.ball (0 : ℂ) 1, v ζ / (ζ - z) ∂volume := by
      simp_rw [sub_div]
      exact integral_sub hint_u hint_v1
    rw [hsub_int]
    ring
  have hw_out_diff : DifferentiableAt ℂ w_out z₀ := by
    set s : Set ℂ := Metric.ball z₀ r₀
    have hs : s ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hr₀_pos
    let F : ℂ → ℂ → ℂ := fun z ζ => (u ζ - v ζ) / (ζ - z)
    let F' : ℂ → ℂ → ℂ := fun z ζ => (u ζ - v ζ) / (ζ - z) ^ 2
    have hzero_in : ∀ ζ, ‖ζ‖ ≤ r₁ → u ζ - v ζ = 0 := fun ζ hζ => by rw [hv_eq_u ζ hζ, sub_self]
    have hdist_ge : ∀ z ∈ s, ∀ ζ : ℂ, r₁ < ‖ζ‖ → r₀ ≤ ‖ζ - z‖ := by
      intro z hz ζ hζ
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hz_norm : ‖z‖ < ‖z₀‖ + r₀ := by
        have htri : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
          have := norm_add_le (z - z₀) z₀
          simpa [sub_add_cancel] using this
        linarith [htri, hz]
      calc
        r₀ = r₁ - (‖z₀‖ + r₀) := by dsimp [r₀]; ring
        _ ≤ ‖ζ‖ - ‖z‖ := sub_le_sub hζ.le hz_norm.le
        _ ≤ ‖ζ - z‖ := norm_sub_norm_le ζ z
    have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
      refine Eventually.of_forall fun z => ?_
      dsimp [F]
      have heq : (fun ζ => (u ζ - v ζ) / (ζ - z)) = fun ζ => (u ζ - v ζ) * (ζ - z)⁻¹ := by
        ext ζ; rw [div_eq_mul_inv]
      rw [heq]
      exact (hu_meas.sub hv_meas.restrict).mul
        (continuous_id.sub continuous_const).measurable.inv.aestronglyMeasurable
    have hF_int : Integrable (F z₀) (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
      exact ((integrableOn_u_div_sub hu_meas hu_bdd z₀).sub
        (integrableOn_u_div_sub hv_meas.restrict hv_bdd z₀)).congr_fun
        (fun ζ _ => (sub_div _ _ _).symm) measurableSet_ball
    have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (Metric.ball (0 : ℂ) 1)) := by
      dsimp [F']
      have heq : (fun ζ => (u ζ - v ζ) / (ζ - z₀) ^ 2) = fun ζ => (u ζ - v ζ) * ((ζ - z₀) ^ 2)⁻¹ := by
        ext ζ; rw [div_eq_mul_inv]
      rw [heq]
      exact (hu_meas.sub hv_meas.restrict).mul
        ((continuous_id.sub continuous_const).pow 2).measurable.inv.aestronglyMeasurable
    have h_bound : ∀ᵐ ζ ∂(volume.restrict (Metric.ball (0 : ℂ) 1)),
        ∀ z ∈ s, ‖F' z ζ‖ ≤ (2 * max M 0) * (r₀ ^ 2)⁻¹ := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ z hz
      by_cases hζ_in : ‖ζ‖ ≤ r₁
      · simp [F', hzero_in ζ hζ_in]
        positivity
      · have hge := hdist_ge z hz ζ (lt_of_not_ge hζ_in)
        have hnum : ‖u ζ - v ζ‖ ≤ 2 * max M 0 := by
          calc ‖u ζ - v ζ‖ ≤ ‖u ζ‖ + ‖v ζ‖ := norm_sub_le _ _
            _ ≤ max M 0 + max M 0 := add_le_add ((hu_bdd ζ hζ).trans (le_max_left _ _)) (hv_bdd ζ hζ)
            _ = 2 * max M 0 := by ring
        dsimp [F']
        rw [norm_div, norm_pow, div_eq_mul_inv]
        exact mul_le_mul hnum (inv_anti₀ (sq_pos_of_pos hr₀_pos) (by nlinarith))
          (inv_nonneg.mpr (sq_nonneg _)) (by positivity)
    have hbound_int : Integrable (fun _ : ℂ => (2 * max M 0) * (r₀ ^ 2)⁻¹)
        (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
      integrableOn_const (C := (2 * max M 0) * (r₀ ^ 2)⁻¹) (hs := measure_ball_lt_top.ne)
    have h_diff : ∀ᵐ ζ ∂(volume.restrict (Metric.ball (0 : ℂ) 1)),
        ∀ z ∈ s, HasDerivAt (F · ζ) (F' z ζ) z := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with ζ _ z hz
      by_cases hζ_in : ‖ζ‖ ≤ r₁
      · simp [F, F', hzero_in ζ hζ_in, hasDerivAt_const]
      · have hne : ζ - z ≠ 0 := by
          intro h0
          have := hdist_ge z hz ζ (lt_of_not_ge hζ_in)
          rw [h0, norm_zero] at this
          linarith
        have hden : HasDerivAt (fun w : ℂ => ζ - w) (-1) z := by
          simpa [sub_eq_add_neg] using ((hasDerivAt_id z).neg.const_add ζ)
        have hq := (hasDerivAt_const z (u ζ - v ζ)).div hden hne
        refine hq.congr_deriv ?_
        ring
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
      h_bound hbound_int h_diff).2
    exact (hd.const_mul (-(π : ℂ)⁻¹)).differentiableAt
  have hw_out_res := dbar_eq_zero_of_differentiableAt_complex hw_out_diff
  have hw_in_eq : ∀ z : ℂ, w_in z = -(π : ℂ)⁻¹ * ∫ w : ℂ, v (z + w) / w ∂volume := by
    intro z
    dsimp [w_in]
    congr 1
    rw [← integral_add_right_eq_self (fun ζ : ℂ => v ζ / (ζ - z)) z]
    congr 1
    ext w
    simp [add_sub_cancel_left, add_comm]
  obtain ⟨Kv, hKv_pos, hKv⟩ : ∃ Kv : ℝ, 0 < Kv ∧ ∀ x : ℂ, ‖fderiv ℝ v x‖ ≤ Kv := by
    have hf_cont : Continuous (fderiv ℝ v) := hv_c1.continuous_fderiv one_ne_zero
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
      hf_cont.continuousOn
    refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun x => ?_⟩
    by_cases hx : ‖x‖ ≤ R
    · exact (hC x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)).trans (le_max_left C 1)
    · have hev : v =ᶠ[𝓝 x] 0 := by
        have hopen : IsOpen {w : ℂ | R < ‖w‖} := isOpen_lt continuous_const continuous_norm
        filter_upwards [hopen.mem_nhds (lt_of_not_ge hx)] with w hw
        exact hv_supp w hw.le
      rw [hev.fderiv_eq]
      simp [le_max_right C 1 |>.trans' zero_le_one]
  set R' : ℝ := R + ‖z₀‖ + 1
  have hR'_pos : 0 < R' := by dsimp [R']; positivity
  have hv_shift_supp : ∀ z ∈ Metric.ball z₀ 1, ∀ w : ℂ, R' ≤ ‖w‖ → v (z + w) = 0 := by
    intro z hz w hw
    apply hv_supp
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hz_norm : ‖z‖ < ‖z₀‖ + 1 := by
      have htri : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
        have := norm_add_le (z - z₀) z₀
        simpa [sub_add_cancel] using this
      linarith [htri, hz]
    calc R = R' - (‖z₀‖ + 1) := by dsimp [R']; ring
      _ ≤ ‖w‖ - ‖z‖ := sub_le_sub hw hz_norm.le
      _ = ‖w‖ - ‖-z‖ := by simp
      _ ≤ ‖w - (-z)‖ := norm_sub_norm_le w (-z)
      _ = ‖z + w‖ := by simp [add_comm]
  have hf_shift_supp : ∀ z ∈ Metric.ball z₀ 1, ∀ w : ℂ, R' < ‖w‖ → fderiv ℝ v (z + w) = 0 := by
    intro z hz w hw
    have hev : v =ᶠ[𝓝 (z + w)] 0 := by
      have hopen : IsOpen {x : ℂ | R < ‖x‖} := isOpen_lt continuous_const continuous_norm
      have hgt : R < ‖z + w‖ := by
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have hz_norm : ‖z‖ < ‖z₀‖ + 1 := by
          have htri : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
            have := norm_add_le (z - z₀) z₀
            simpa [sub_add_cancel] using this
          linarith [htri, hz]
        calc R = R' - (‖z₀‖ + 1) := by dsimp [R']; ring
          _ < ‖w‖ - ‖z‖ := sub_lt_sub hw hz_norm
          _ = ‖w‖ - ‖-z‖ := by simp
          _ ≤ ‖w - (-z)‖ := norm_sub_norm_le w (-z)
          _ = ‖z + w‖ := by simp [add_comm]
      filter_upwards [hopen.mem_nhds hgt] with x hx
      exact hv_supp x hx.le
    rw [hev.fderiv_eq]
    simp
  let G : ℂ → ℂ → ℂ := fun z w => v (z + w) / w
  let G' : ℂ → ℂ → ℂ →L[ℝ] ℂ := fun z w =>
    ((ContinuousLinearMap.mul ℂ ℂ w⁻¹).restrictScalars ℝ).comp (fderiv ℝ v (z + w))
  let bound : ℂ → ℝ := (Metric.ball (0 : ℂ) (R' + 1)).indicator fun w => Kv * ‖w‖⁻¹
  have hbound_int : Integrable bound volume := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact (integrableOn_norm_inv_ball (R' + 1)).const_mul Kv
  have hG_int : ∀ z ∈ Metric.ball z₀ 1, Integrable (G z) volume := by
    intro z hz
    have hm : Measurable (G z) :=
      (hv_c1.continuous.comp (continuous_const.add continuous_id)).measurable.div measurable_id
    refine Integrable.mono' (hbound_int.const_mul (max M 0 / Kv + 1)) hm.aestronglyMeasurable ?_
    filter_upwards with w
    by_cases hw : w ∈ Metric.ball (0 : ℂ) (R' + 1)
    · dsimp [bound, G]
      rw [indicator_of_mem hw, norm_div, div_eq_mul_inv]
      have hvw : ‖v (z + w)‖ ≤ max M 0 := by
        by_cases h1 : z + w ∈ Metric.ball (0 : ℂ) 1
        · exact hv_bdd _ h1
        · have hR1 : R ≤ ‖z + w‖ := by
            rw [Metric.mem_ball, dist_zero_right, not_lt] at h1
            linarith
          rw [hv_supp _ hR1, norm_zero]
          exact le_max_right M 0
      calc
        ‖v (z + w)‖ * ‖w‖⁻¹ ≤ max M 0 * ‖w‖⁻¹ :=
            mul_le_mul_of_nonneg_right hvw (inv_nonneg.mpr (norm_nonneg _))
        _ ≤ (max M 0 / Kv + 1) * (Kv * ‖w‖⁻¹) := by
            have hKne : Kv ≠ 0 := hKv_pos.ne'
            have h1 : max M 0 ≤ (max M 0 / Kv + 1) * Kv := by
              rw [add_mul, div_mul_cancel₀ _ hKne, one_mul]
              linarith
            calc max M 0 * ‖w‖⁻¹ ≤ ((max M 0 / Kv + 1) * Kv) * ‖w‖⁻¹ :=
                mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (norm_nonneg _))
              _ = (max M 0 / Kv + 1) * (Kv * ‖w‖⁻¹) := by ring
    · have hgt : R' ≤ ‖w‖ := by
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hw
        linarith
      dsimp [G]
      rw [hv_shift_supp z hz w hgt, zero_div, norm_zero]
      exact mul_nonneg (by positivity)
        (indicator_nonneg (fun _ _ => mul_nonneg hKv_pos.le (inv_nonneg.mpr (norm_nonneg _))) _)
  have hG_meas_nhds : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (G z) volume := by
    filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
    exact (hG_int z hz).1
  have hG'_meas : Measurable (G' z₀) := by
    have hmul_cont : Continuous (fun c : ℂ => (ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ) := by
      rw [Metric.continuous_iff]
      intro c₀ ε hε
      refine ⟨ε, hε, fun c hc => ?_⟩
      rw [dist_eq_norm] at hc ⊢
      refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (c - c₀)) fun x => ?_) hc
      simp only [sub_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.mul_apply', ← sub_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right le_rfl (norm_nonneg x)
    have hf_cont : Continuous (fun w => fderiv ℝ v (z₀ + w)) :=
      (hv_c1.continuous_fderiv one_ne_zero).comp (continuous_const.add continuous_id)
    have hm1 : Measurable (fun w : ℂ => (ContinuousLinearMap.mul ℂ ℂ w⁻¹).restrictScalars ℝ) :=
      hmul_cont.measurable.comp measurable_inv
    have hcomp_cont : Continuous (fun p : (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) => p.1.comp p.2) :=
      (ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).continuous₂
    exact hcomp_cont.measurable.comp (hm1.prodMk hf_cont.measurable)
  have hG'_bound : ∀ᵐ w ∂volume, ∀ z ∈ Metric.ball z₀ 1, ‖G' z w‖ ≤ bound w := by
    filter_upwards with w z hz
    by_cases hw : w ∈ Metric.ball (0 : ℂ) (R' + 1)
    · dsimp [bound]
      rw [indicator_of_mem hw]
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hKv_pos.le (inv_nonneg.mpr (norm_nonneg _)))
        fun h => ?_
      simp only [G', ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.mul_apply', norm_mul, norm_inv]
      calc
        ‖w‖⁻¹ * ‖fderiv ℝ v (z + w) h‖
          ≤ ‖w‖⁻¹ * (‖fderiv ℝ v (z + w)‖ * ‖h‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (inv_nonneg.mpr (norm_nonneg _))
        _ ≤ ‖w‖⁻¹ * (Kv * ‖h‖) := by
            gcongr
            exact hKv (z + w)
        _ = Kv * ‖w‖⁻¹ * ‖h‖ := by ring
    · have hgt : R' < ‖w‖ := by
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hw
        linarith
      dsimp [bound]
      rw [indicator_of_notMem hw]
      simp [G', hf_shift_supp z hz w hgt]
  have hG'_diff : ∀ᵐ w ∂volume, ∀ z ∈ Metric.ball z₀ 1, HasFDerivAt (G · w) (G' z w) z := by
    have hne : ({(0 : ℂ)}ᶜ : Set ℂ) ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton 0)
    filter_upwards [hne] with w hw0 z _
    have hw0' : w ≠ 0 := by simpa using hw0
    have hd1 : HasFDerivAt (fun x : ℂ => v (x + w)) (fderiv ℝ v (z + w)) z := by
      have hv_diff : HasFDerivAt v (fderiv ℝ v (z + w)) (z + w) :=
        (hv_c1.differentiable one_ne_zero (z + w)).hasFDerivAt
      have hadd : HasFDerivAt (fun x : ℂ => x + w) (ContinuousLinearMap.id ℝ ℂ) z :=
        (hasFDerivAt_id z).add_const w
      have hc := hv_diff.comp z hadd
      rw [ContinuousLinearMap.comp_id] at hc
      exact hc
    have hd2 : HasFDerivAt (fun x : ℂ => w⁻¹ * x)
        ((ContinuousLinearMap.mul ℂ ℂ w⁻¹).restrictScalars ℝ) (v (z + w)) :=
      ((ContinuousLinearMap.mul ℂ ℂ w⁻¹).restrictScalars ℝ).hasFDerivAt
    have hcomp := hd2.comp z hd1
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x => by
      simp [G, div_eq_mul_inv, mul_comm])
  have hFDeriv_int : HasFDerivAt (fun z => ∫ w : ℂ, G z w ∂volume) (∫ w : ℂ, G' z₀ w ∂volume) z₀ :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
      hG_meas_nhds (hG_int z₀ (Metric.mem_ball_self zero_lt_one)) hG'_meas.aestronglyMeasurable
      hG'_bound hbound_int hG'_diff
  have hG'_int : Integrable (G' z₀) volume :=
    Integrable.mono' hbound_int hG'_meas.aestronglyMeasurable
      (hG'_bound.mono fun w hw => hw z₀ (Metric.mem_ball_self zero_lt_one))
  have hw_in_fderiv : HasFDerivAt w_in
      (((ContinuousLinearMap.mul ℂ ℂ (-(π : ℂ)⁻¹)).restrictScalars ℝ).comp (∫ w : ℂ, G' z₀ w ∂volume)) z₀ := by
    have heq : w_in = fun z => -(π : ℂ)⁻¹ * ∫ w : ℂ, G z w ∂volume := funext hw_in_eq
    rw [heq]
    exact ((ContinuousLinearMap.mul ℂ ℂ (-(π : ℂ)⁻¹)).restrictScalars ℝ).hasFDerivAt.comp z₀
      hFDeriv_int
  have hw_in_diff : DifferentiableAt ℝ w_in z₀ := hw_in_fderiv.differentiableAt
  have happly_int : ∀ h : ℂ, (∫ w : ℂ, G' z₀ w ∂volume) h = ∫ w : ℂ, G' z₀ w h ∂volume := by
    intro h
    exact ((ContinuousLinearMap.apply ℝ ℂ h).integral_comp_comm hG'_int).symm
  have hw_in_dbar : dbar w_in z₀ = -(π : ℂ)⁻¹ * ∫ w : ℂ, dbar v (z₀ + w) / w ∂volume := by
    simp only [dbar, hw_in_fderiv.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.mul_apply', happly_int]
    have hG'1 : Integrable (fun w : ℂ => G' z₀ w 1) volume :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).integrable_comp hG'_int
    have hG'I : Integrable (fun w : ℂ => G' z₀ w Complex.I) volume :=
      (ContinuousLinearMap.apply ℝ ℂ Complex.I).integrable_comp hG'_int
    have hfactor : (2 : ℂ)⁻¹ * (-(π : ℂ)⁻¹ * (∫ w : ℂ, G' z₀ w 1 ∂volume) +
        Complex.I * (-(π : ℂ)⁻¹ * (∫ w : ℂ, G' z₀ w Complex.I ∂volume))) =
        -(π : ℂ)⁻¹ * ((2 : ℂ)⁻¹ * ((∫ w : ℂ, G' z₀ w 1 ∂volume) +
          Complex.I * (∫ w : ℂ, G' z₀ w Complex.I ∂volume))) := by ring
    rw [hfactor]
    congr 1
    rw [← integral_const_mul (Complex.I), ← integral_add hG'1 (hG'I.const_mul Complex.I),
      ← integral_const_mul (2 : ℂ)⁻¹]
    congr 1
    ext w
    simp [G', div_eq_mul_inv]
    ring
  have hpomp : -(π : ℂ)⁻¹ * ∫ w : ℂ, dbar v (z₀ + w) / w ∂volume = v z₀ := by
    let g : ℂ → ℂ := fun w => v (z₀ + w)
    have hg_c1 : ContDiff ℝ 1 g := hv_c1.comp (contDiff_const.add contDiff_id)
    have hg_supp : ∀ w : ℂ, R' ≤ ‖w‖ → g w = 0 :=
      fun w hw => hv_shift_supp z₀ (Metric.mem_ball_self zero_lt_one) w hw
    have hdbar_g : ∀ w : ℂ, dbar g w = dbar v (z₀ + w) := by
      intro w
      have hfd : fderiv ℝ g w = fderiv ℝ v (z₀ + w) := by
        have h1 : HasFDerivAt v (fderiv ℝ v (z₀ + w)) (z₀ + w) :=
          (hv_c1.differentiable one_ne_zero (z₀ + w)).hasFDerivAt
        have h2 : HasFDerivAt (fun x : ℂ => z₀ + x) (ContinuousLinearMap.id ℝ ℂ) w :=
          (hasFDerivAt_id w).const_add z₀
        have hc := h1.comp w h2
        rw [ContinuousLinearMap.comp_id] at hc
        exact hc.fderiv
      simp [dbar, hfd]
    have hp := pompeiu_zero hg_c1 hR'_pos hg_supp
    simp_rw [hdbar_g] at hp
    simpa [g] using hp
  have hv_z₀ : v z₀ = u z₀ := hv_eq_u z₀ hz₀_r₁.le
  have hsum_diff : DifferentiableAt ℝ (fun z => w_out z + w_in z) z₀ :=
    hw_out_res.1.add hw_in_diff
  have hsum_dbar : dbar (fun z => w_out z + w_in z) z₀ = u z₀ := by
    rw [dbar_add hw_out_res.1 hw_in_diff, hw_out_res.2, zero_add, hw_in_dbar, hpomp, hv_z₀]
  exact ⟨(dbar_congr hw_split).1.mpr hsum_diff, (dbar_congr hw_split).2.trans hsum_dbar⟩

lemma part2_dbar {u : ℂ → ℂ}
    (hu_c1 : ContDiffOn ℝ 1 u (Metric.ball (0 : ℂ) 1))
    {M : ℝ} (hu_bdd : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖u ζ‖ ≤ M)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableAt ℝ (canonicalSol u) z ∧ dbar (canonicalSol u) z = u z := by
  have hu_meas : AEStronglyMeasurable u (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
    hu_c1.continuousOn.aestronglyMeasurable measurableSet_ball
  have heq : canonicalSol u =ᶠ[𝓝 z] fun w => cauchyTransform u w - bergmanProj (cauchyTransform u) w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
    exact part1_identity hu_meas hu_bdd hw
  have h1 := differentiableAt_dbar_cauchyTransform hu_c1 hu_bdd hz
  have h2 := differentiableAt_bergmanProj_cauchyTransform hu_meas hu_bdd hz
  have hsub_diff : DifferentiableAt ℝ (fun w => cauchyTransform u w - bergmanProj (cauchyTransform u) w) z :=
    h1.1.sub h2.1
  have hsub_dbar : dbar (fun w => cauchyTransform u w - bergmanProj (cauchyTransform u) w) z = u z := by
    rw [dbar_sub h1.1 h2.1, h1.2, h2.2, sub_zero]
  exact ⟨(dbar_congr heq).1.mpr hsub_diff, (dbar_congr heq).2.trans hsub_dbar⟩

/-! ### Part 3: Orthogonality to Bergman space -/

lemma norm_canonicalSol_le {u : ℂ → ℂ}
    (_hu_meas : AEStronglyMeasurable u (volume.restrict (Metric.ball (0 : ℂ) 1)))
    {M : ℝ} (hu_bdd : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖u ζ‖ ≤ M)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖canonicalSol u z‖ ≤ 8 * max M 0 := by
  have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hnorm_bound : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      ‖((1 - ((‖ζ‖ : ℝ) ^ 2 : ℂ)) * u ζ) / ((1 - starRingEnd ℂ ζ * z) * (ζ - z))‖ ≤
        2 * max M 0 * ‖ζ - z‖⁻¹ := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hζ
    have h1ζ_pos : 0 < 1 - ‖ζ‖ := sub_pos.mpr hζ_norm
    have hden_ge : 1 - ‖ζ‖ ≤ ‖1 - starRingEnd ℂ ζ * z‖ := by
      have := norm_one_sub_mul_ge (a := starRingEnd ℂ ζ) (b := z)
        (by simpa [Complex.norm_conj] using hζ_norm) hz_norm
      simpa [Complex.norm_conj] using this
    have hnum_le : ‖(1 : ℂ) - ((‖ζ‖ : ℝ) ^ 2 : ℂ)‖ ≤ 2 * (1 - ‖ζ‖) := by
      have hreal : ((1 : ℂ) - ((‖ζ‖ : ℝ) ^ 2 : ℂ)) = ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [norm_nonneg ζ, hζ_norm])]
      nlinarith [norm_nonneg ζ, hζ_norm]
    rw [norm_div, norm_mul, norm_mul, div_eq_mul_inv, mul_inv, mul_comm ‖1 - starRingEnd ℂ ζ * z‖⁻¹]
    have hratio : ‖(1 : ℂ) - ((‖ζ‖ : ℝ) ^ 2 : ℂ)‖ * ‖1 - starRingEnd ℂ ζ * z‖⁻¹ ≤ 2 := by
      calc ‖(1 : ℂ) - ((‖ζ‖ : ℝ) ^ 2 : ℂ)‖ * ‖1 - starRingEnd ℂ ζ * z‖⁻¹
          ≤ (2 * (1 - ‖ζ‖)) * (1 - ‖ζ‖)⁻¹ :=
            mul_le_mul hnum_le (inv_anti₀ h1ζ_pos hden_ge) (inv_nonneg.mpr (norm_nonneg _)) (by linarith)
        _ = 2 := by field_simp [h1ζ_pos.ne']
    calc ‖(1 : ℂ) - ((‖ζ‖ : ℝ) ^ 2 : ℂ)‖ * ‖u ζ‖ * (‖ζ - z‖⁻¹ * ‖1 - starRingEnd ℂ ζ * z‖⁻¹)
        = (‖(1 : ℂ) - ((‖ζ‖ : ℝ) ^ 2 : ℂ)‖ * ‖1 - starRingEnd ℂ ζ * z‖⁻¹) * ‖u ζ‖ * ‖ζ - z‖⁻¹ := by ring
      _ ≤ 2 * max M 0 * ‖ζ - z‖⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (norm_nonneg _))
          exact mul_le_mul hratio ((hu_bdd ζ hζ).trans (le_max_left _ _)) (norm_nonneg _) zero_le_two
  have hint_norm : IntegrableOn (fun ζ => 2 * max M 0 * ‖ζ - z‖⁻¹) (Metric.ball (0 : ℂ) 1) volume :=
    (integrableOn_sub_inv_ball z).const_mul _
  have h1 : ‖∫ ζ in Metric.ball (0 : ℂ) 1,
      ((1 - ((‖ζ‖ : ℝ) ^ 2 : ℂ)) * u ζ) / ((1 - starRingEnd ℂ ζ * z) * (ζ - z)) ∂volume‖ ≤
      ∫ ζ in Metric.ball (0 : ℂ) 1, 2 * max M 0 * ‖ζ - z‖⁻¹ ∂volume := by
    refine norm_integral_le_of_norm_le hint_norm ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
    exact hnorm_bound ζ hζ
  have h2 : ∫ ζ in Metric.ball (0 : ℂ) 1, 2 * max M 0 * ‖ζ - z‖⁻¹ ∂volume ≤ 8 * π * max M 0 := by
    rw [integral_const_mul]
    have := integral_sub_inv_ball_le hz
    nlinarith [le_max_right M 0]
  rw [canonicalSol, norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  calc π⁻¹ * ‖∫ ζ in Metric.ball (0 : ℂ) 1,
          ((1 - ((‖ζ‖ : ℝ) ^ 2 : ℂ)) * u ζ) / ((1 - starRingEnd ℂ ζ * z) * (ζ - z)) ∂volume‖
      ≤ π⁻¹ * (8 * π * max M 0) := mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr Real.pi_pos.le)
    _ = 8 * max M 0 := by field_simp [Real.pi_ne_zero]

lemma integral_kernel_holomorphic_eq_zero {g : ℂ → ℂ} {R₀ : ℝ} (hR₀ : 1 < R₀)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R₀))
    {ξ : ℂ} (hξ : ξ ∈ Metric.ball (0 : ℂ) 1) :
    (∫ z in Metric.ball (0 : ℂ) 1,
      ((1 : ℂ) / (ξ - z) - starRingEnd ℂ ξ / (1 - starRingEnd ℂ ξ * z)) * starRingEnd ℂ (g z) ∂volume) = 0 := by
  have hg_cont : ContinuousOn g (Metric.closedBall (0 : ℂ) 1) :=
    hg.continuousOn.mono (Metric.closedBall_subset_ball hR₀)
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg_cont
  have hMg_pos : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ max Mg 0 :=
    fun z hz => (hMg z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _)
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
    (hg_cont.mono Metric.ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  have hξ_norm : ‖ξ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hξ
  have hint1 : IntegrableOn (fun z : ℂ => g z / (starRingEnd ℂ ξ - starRingEnd ℂ z))
      (Metric.ball (0 : ℂ) 1) volume := by
    refine Integrable.mono' ((integrableOn_sub_inv_ball ξ).const_mul (max Mg 0)) ?_ ?_
    · have heq : (fun z : ℂ => g z / (starRingEnd ℂ ξ - starRingEnd ℂ z)) =
          fun z => g z * (starRingEnd ℂ ξ - starRingEnd ℂ z)⁻¹ := by
        ext z; rw [div_eq_mul_inv]
      rw [heq]
      exact hg_meas.mul (measurable_const.sub Complex.continuous_conj.measurable).inv.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      rw [norm_div, div_eq_mul_inv]
      have hconj : ‖starRingEnd ℂ ξ - starRingEnd ℂ z‖ = ‖z - ξ‖ := by
        rw [← map_sub, Complex.norm_conj, norm_sub_rev]
      rw [hconj]
      exact mul_le_mul_of_nonneg_right (hMg_pos z hz) (inv_nonneg.mpr (norm_nonneg _))
  have hint2 : IntegrableOn (fun z : ℂ => (ξ / (1 - ξ * starRingEnd ℂ z)) * g z)
      (Metric.ball (0 : ℂ) 1) volume := by
    have h1ξ : 0 < 1 - ‖ξ‖ := sub_pos.mpr hξ_norm
    refine Integrable.mono'
      (integrableOn_const (C := (1 - ‖ξ‖)⁻¹ * max Mg 0) (hs := measure_ball_lt_top.ne))
      ?_ ?_
    · have hm : Measurable (fun z : ℂ => ξ / (1 - ξ * starRingEnd ℂ z)) :=
        measurable_const.div (measurable_const.sub (measurable_const.mul Complex.continuous_conj.measurable))
      exact hm.aestronglyMeasurable.mul hg_meas
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hge : 1 - ‖ξ‖ ≤ ‖1 - ξ * starRingEnd ℂ z‖ :=
        norm_one_sub_mul_ge hξ_norm (by simpa [Complex.norm_conj] using hz_norm)
      rw [norm_mul, norm_div, div_eq_mul_inv]
      refine mul_le_mul ?_ (hMg_pos z hz) (norm_nonneg _) (inv_nonneg.mpr h1ξ.le)
      simpa using mul_le_mul hξ_norm.le (inv_anti₀ h1ξ hge) (inv_nonneg.mpr (norm_nonneg _)) zero_le_one
  have hconj_int :
      starRingEnd ℂ (∫ z in Metric.ball (0 : ℂ) 1,
        ((1 : ℂ) / (ξ - z) - starRingEnd ℂ ξ / (1 - starRingEnd ℂ ξ * z)) * starRingEnd ℂ (g z) ∂volume) =
        (∫ z in Metric.ball (0 : ℂ) 1, g z / (starRingEnd ℂ ξ - starRingEnd ℂ z) ∂volume) -
          ∫ z in Metric.ball (0 : ℂ) 1, (ξ / (1 - ξ * starRingEnd ℂ z)) * g z ∂volume := by
    rw [← integral_conj, ← integral_sub hint1 hint2]
    congr 1
    ext z
    simp only [map_mul, map_sub, map_div₀, map_one, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  suffices hdiff0 :
      (∫ z in Metric.ball (0 : ℂ) 1, g z / (starRingEnd ℂ ξ - starRingEnd ℂ z) ∂volume) =
        ∫ z in Metric.ball (0 : ℂ) 1, (ξ / (1 - ξ * starRingEnd ℂ z)) * g z ∂volume by
    have h0 : starRingEnd ℂ (∫ z in Metric.ball (0 : ℂ) 1,
        ((1 : ℂ) / (ξ - z) - starRingEnd ℂ ξ / (1 - starRingEnd ℂ ξ * z)) * starRingEnd ℂ (g z) ∂volume) = 0 := by
      rw [hconj_int, hdiff0, sub_self]
    exact (map_eq_zero (starRingEnd ℂ)).mp h0
  rw [integral_ball_polar zero_lt_one hint1, integral_ball_polar zero_lt_one hint2]
  have htheta1 : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → r ≠ ‖ξ‖ →
      (∫ θ in (-π)..π, g (circleMap (0 : ℂ) r θ) / (starRingEnd ℂ ξ - starRingEnd ℂ (circleMap (0 : ℂ) r θ))) =
        if r < ‖ξ‖ then
          (2 * π : ℂ) / starRingEnd ℂ ξ * g (((r : ℂ) ^ 2) / starRingEnd ℂ ξ)
        else 0 := by
    intro r hr hr_ne
    have hr_pos : 0 < r := hr.1
    have hper : Function.Periodic
        (fun θ => g (circleMap (0 : ℂ) r θ) / (starRingEnd ℂ ξ - starRingEnd ℂ (circleMap (0 : ℂ) r θ)))
        (2 * π) := fun θ => by simp [periodic_circleMap 0 r θ]
    have hshift :
        (∫ θ in (-π)..π, g (circleMap (0 : ℂ) r θ) /
          (starRingEnd ℂ ξ - starRingEnd ℂ (circleMap (0 : ℂ) r θ))) =
          ∫ θ in (0 : ℝ)..(2 * π), g (circleMap (0 : ℂ) r θ) /
            (starRingEnd ℂ ξ - starRingEnd ℂ (circleMap (0 : ℂ) r θ)) := by
      have h := hper.intervalIntegral_add_eq (-π) 0
      have h1 : -π + 2 * π = π := by ring
      have h2 : (0 : ℝ) + 2 * π = 2 * π := by ring
      rw [h1, h2] at h
      exact h
    rw [hshift]
    have hcirc :
        (∫ θ in (0 : ℝ)..(2 * π), g (circleMap (0 : ℂ) r θ) /
          (starRingEnd ℂ ξ - starRingEnd ℂ (circleMap (0 : ℂ) r θ))) =
          (Complex.I)⁻¹ * ∮ w in C((0 : ℂ), r),
            (g w / (starRingEnd ℂ ξ - starRingEnd ℂ w)) / w := by
      rw [circleIntegral, ← intervalIntegral.integral_const_mul]
      congr 1
      ext θ
      have hw : circleMap (0 : ℂ) r θ ≠ 0 := by simp [circleMap, hr_pos.ne', Complex.exp_ne_zero]
      rw [deriv_circleMap, smul_eq_mul]
      field_simp [hw, Complex.I_ne_zero]
    rw [hcirc]
    have hrew :
        (∮ w in C((0 : ℂ), r), (g w / (starRingEnd ℂ ξ - starRingEnd ℂ w)) / w) =
          ∮ w in C((0 : ℂ), r), g w / (w * starRingEnd ℂ ξ - ((r : ℂ) ^ 2)) := by
      refine circleIntegral.integral_congr hr_pos.le fun w hw => ?_
      rw [Metric.mem_sphere, dist_zero_right] at hw
      have hw0 : w ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw; linarith
      have hconj : starRingEnd ℂ w = ((r : ℂ) ^ 2) / w := by
        apply eq_div_of_mul_eq hw0
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
        norm_cast
      rw [hconj]
      field_simp [hw0]
    rw [hrew]
    by_cases hξ0 : ξ = 0
    · subst hξ0
      have hnot : ¬ (r < ‖(0 : ℂ)‖) := by simp [hr_pos.le]
      rw [if_neg hnot]
      have hcongr : Set.EqOn (fun w : ℂ => g w / (w * starRingEnd ℂ 0 - ((r : ℂ) ^ 2)))
          (fun w : ℂ => -((r : ℂ) ^ 2)⁻¹ * g w) (Metric.sphere (0 : ℂ) r) := by
        intro w _
        simp [div_eq_mul_inv]
        ring
      rw [circleIntegral.integral_congr hr_pos.le hcongr]
      have hd : DiffContOnCl ℂ (fun w : ℂ => -((r : ℂ) ^ 2)⁻¹ * g w) (Metric.ball (0 : ℂ) r) := by
        refine DifferentiableOn.diffContOnCl ?_
        exact (hg.mono (Set.Subset.trans Metric.closure_ball_subset_closedBall
          (Metric.closedBall_subset_ball (hr.2.trans hR₀)))).const_mul _
      rw [hd.circleIntegral_eq_zero hr_pos.le, mul_zero]
    · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
      have hξ_conj_ne : starRingEnd ℂ ξ ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hξ0
      by_cases hr_lt_ξ : r < ‖ξ‖
      · rw [if_pos hr_lt_ξ]
        set p := ((r : ℂ) ^ 2) / starRingEnd ℂ ξ
        have hp_mem : p ∈ Metric.ball (0 : ℂ) r := by
          rw [Metric.mem_ball, dist_zero_right, norm_div, norm_pow, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hr_pos, Complex.norm_conj]
          rw [div_lt_iff₀ hξ_pos]
          nlinarith
        have hcongr : Set.EqOn (fun w : ℂ => g w / (w * starRingEnd ℂ ξ - ((r : ℂ) ^ 2)))
            (fun w : ℂ => ((starRingEnd ℂ ξ)⁻¹ * g w) / (w - p)) (Metric.sphere (0 : ℂ) r) := by
          intro w _
          dsimp [p]
          field_simp [hξ_conj_ne]
        rw [circleIntegral.integral_congr hr_pos.le hcongr]
        have hd : DiffContOnCl ℂ (fun w : ℂ => (starRingEnd ℂ ξ)⁻¹ * g w) (Metric.ball (0 : ℂ) r) := by
          refine DifferentiableOn.diffContOnCl ?_
          exact (hg.mono (Set.Subset.trans Metric.closure_ball_subset_closedBall
            (Metric.closedBall_subset_ball (hr.2.trans hR₀)))).const_mul _
        have hcif := hd.circleIntegral_sub_inv_smul hp_mem
        have hcif' : (∮ w in C((0 : ℂ), r), ((starRingEnd ℂ ξ)⁻¹ * g w) / (w - p)) =
            (2 * π * Complex.I : ℂ) * ((starRingEnd ℂ ξ)⁻¹ * g p) := by
          convert hcif using 1
          · refine circleIntegral.integral_congr hr_pos.le fun w hw => ?_
            simp [smul_eq_mul, inv_mul_eq_div]
          · simp [smul_eq_mul]
        rw [hcif']
        dsimp [p]
        field_simp [Complex.I_ne_zero, hξ_conj_ne]
      · rw [if_neg hr_lt_ξ]
        have hξ_gt : ‖ξ‖ < r := lt_of_le_of_ne (le_of_not_gt hr_lt_ξ) hr_ne.symm
        have hden_ne : ∀ w ∈ Metric.closedBall (0 : ℂ) r, w * starRingEnd ℂ ξ - ((r : ℂ) ^ 2) ≠ 0 := by
          intro w hw h0
          rw [Metric.mem_closedBall, dist_zero_right] at hw
          have h1 : ‖w * starRingEnd ℂ ξ‖ = ‖((r : ℂ) ^ 2)‖ := by rw [sub_eq_zero.mp h0]
          rw [norm_mul, Complex.norm_conj, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hr_pos] at h1
          nlinarith [norm_nonneg w]
        have hd : DiffContOnCl ℂ (fun w : ℂ => g w / (w * starRingEnd ℂ ξ - ((r : ℂ) ^ 2)))
            (Metric.ball (0 : ℂ) r) := by
          refine DifferentiableOn.diffContOnCl ?_
          intro w hw
          have hw' : w ∈ Metric.closedBall (0 : ℂ) r := Metric.closure_ball_subset_closedBall hw
          have hgw := hg.differentiableAt
            (Metric.isOpen_ball.mem_nhds (Metric.closedBall_subset_ball (hr.2.trans hR₀) hw'))
          have hden : DifferentiableAt ℂ (fun z : ℂ => z * starRingEnd ℂ ξ - ((r : ℂ) ^ 2)) w :=
            (differentiableAt_id.mul_const _).sub_const _
          exact (hgw.div hden (hden_ne w hw')).differentiableWithinAt
        rw [hd.circleIntegral_eq_zero hr_pos.le, mul_zero]
  have htheta2 : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 →
      (∫ θ in (-π)..π, (ξ / (1 - ξ * starRingEnd ℂ (circleMap (0 : ℂ) r θ))) * g (circleMap (0 : ℂ) r θ)) =
        (2 * π : ℂ) * ξ * g (ξ * ((r : ℂ) ^ 2)) := by
    intro r hr
    have hr_pos : 0 < r := hr.1
    have hper : Function.Periodic
        (fun θ => (ξ / (1 - ξ * starRingEnd ℂ (circleMap (0 : ℂ) r θ))) * g (circleMap (0 : ℂ) r θ))
        (2 * π) := fun θ => by simp [periodic_circleMap 0 r θ]
    have hshift :
        (∫ θ in (-π)..π, (ξ / (1 - ξ * starRingEnd ℂ (circleMap (0 : ℂ) r θ))) * g (circleMap (0 : ℂ) r θ)) =
          ∫ θ in (0 : ℝ)..(2 * π),
            (ξ / (1 - ξ * starRingEnd ℂ (circleMap (0 : ℂ) r θ))) * g (circleMap (0 : ℂ) r θ) := by
      have h := hper.intervalIntegral_add_eq (-π) 0
      have h1 : -π + 2 * π = π := by ring
      have h2 : (0 : ℝ) + 2 * π = 2 * π := by ring
      rw [h1, h2] at h
      exact h
    rw [hshift]
    have hcirc :
        (∫ θ in (0 : ℝ)..(2 * π),
            (ξ / (1 - ξ * starRingEnd ℂ (circleMap (0 : ℂ) r θ))) * g (circleMap (0 : ℂ) r θ)) =
          (Complex.I)⁻¹ * ∮ w in C((0 : ℂ), r), ((ξ / (1 - ξ * starRingEnd ℂ w)) * g w) / w := by
      rw [circleIntegral, ← intervalIntegral.integral_const_mul]
      congr 1
      ext θ
      have hw : circleMap (0 : ℂ) r θ ≠ 0 := by simp [circleMap, hr_pos.ne', Complex.exp_ne_zero]
      rw [deriv_circleMap, smul_eq_mul]
      field_simp [hw, Complex.I_ne_zero]
    rw [hcirc]
    set q := ξ * ((r : ℂ) ^ 2)
    have hq_mem : q ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hr_pos]
      nlinarith [norm_nonneg ξ, hr.2]
    have hrew :
        (∮ w in C((0 : ℂ), r), ((ξ / (1 - ξ * starRingEnd ℂ w)) * g w) / w) =
          ∮ w in C((0 : ℂ), r), (ξ * g w) / (w - q) := by
      refine circleIntegral.integral_congr hr_pos.le fun w hw => ?_
      rw [Metric.mem_sphere, dist_zero_right] at hw
      have hw0 : w ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw; linarith
      have hconj : starRingEnd ℂ w = ((r : ℂ) ^ 2) / w := by
        apply eq_div_of_mul_eq hw0
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
        norm_cast
      rw [hconj]
      dsimp [q]
      field_simp [hw0]
    rw [hrew]
    have hd : DiffContOnCl ℂ (fun w : ℂ => ξ * g w) (Metric.ball (0 : ℂ) r) := by
      refine DifferentiableOn.diffContOnCl ?_
      exact (hg.mono (Set.Subset.trans Metric.closure_ball_subset_closedBall
        (Metric.closedBall_subset_ball (hr.2.trans hR₀)))).const_mul _
    have hcif := hd.circleIntegral_sub_inv_smul hq_mem
    have hcif' : (∮ w in C((0 : ℂ), r), (ξ * g w) / (w - q)) = (2 * π * Complex.I : ℂ) * (ξ * g q) := by
      convert hcif using 1
      · refine circleIntegral.integral_congr hr_pos.le fun w hw => ?_
        simp [smul_eq_mul, inv_mul_eq_div]
      · simp [smul_eq_mul]
    rw [hcif']
    dsimp [q]
    field_simp [Complex.I_ne_zero]
  have hae1 : ∀ᵐ (r : ℝ) ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      (r : ℂ) * ∫ θ in (-π)..π, g (circleMap (0 : ℂ) r θ) /
          (starRingEnd ℂ ξ - starRingEnd ℂ (circleMap (0 : ℂ) r θ)) =
        if r < ‖ξ‖ then
          (2 * π : ℂ) * (r : ℂ) / starRingEnd ℂ ξ * g (((r : ℂ) ^ 2) / starRingEnd ℂ ξ)
        else 0 := by
    have hne : ({‖ξ‖}ᶜ : Set ℝ) ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton ‖ξ‖)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne] with r hr hr_ne
    rw [mem_singleton_iff] at hr_ne
    rw [htheta1 hr hr_ne]
    split_ifs <;> ring
  have hcongr2 : Set.EqOn
      (fun r : ℝ => (r : ℂ) * ∫ θ in (-π)..π,
        (ξ / (1 - ξ * starRingEnd ℂ (circleMap (0 : ℂ) r θ))) * g (circleMap (0 : ℂ) r θ))
      (fun r : ℝ => (2 * π : ℂ) * (r : ℂ) * ξ * g (ξ * ((r : ℂ) ^ 2))) (Ioo (0 : ℝ) 1) := by
    intro r hr
    dsimp only
    rw [htheta2 hr]
    ring
  rw [integral_congr_ae hae1,
    setIntegral_congr_fun measurableSet_Ioo hcongr2]
  by_cases hξ0 : ξ = 0
  · subst hξ0
    simp only [norm_zero, mul_zero, zero_mul]
    rw [setIntegral_eq_zero_of_forall_eq_zero fun r hr => by simp [not_lt.mpr hr.1.le],
      setIntegral_eq_zero_of_forall_eq_zero fun _ _ => rfl]
  · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    have hξ_conj_ne : starRingEnd ℂ ξ ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hξ0
    have hlhs :
        (∫ r in Ioo (0 : ℝ) 1,
          if r < ‖ξ‖ then (2 * π : ℂ) * (r : ℂ) / starRingEnd ℂ ξ * g (((r : ℂ) ^ 2) / starRingEnd ℂ ξ)
          else 0 ∂volume) =
          ∫ r in (0 : ℝ)..‖ξ‖,
            (2 * π : ℂ) * (r : ℂ) / starRingEnd ℂ ξ * g (((r : ℂ) ^ 2) / starRingEnd ℂ ξ) := by
      rw [intervalIntegral.integral_of_le hξ_pos.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1
      ext r
      by_cases h1 : r ∈ Ioo (0 : ℝ) ‖ξ‖
      · have h2 : r ∈ Ioo (0 : ℝ) 1 := ⟨h1.1, h1.2.trans hξ_norm⟩
        simp [indicator_of_mem h1, indicator_of_mem h2, h1.2]
      · by_cases h2 : r ∈ Ioo (0 : ℝ) 1
        · have hnot : ¬ (r < ‖ξ‖) := fun hlt => h1 ⟨h2.1, hlt⟩
          simp [indicator_of_mem h2, hnot]
        · simp [indicator_of_notMem h1, indicator_of_notMem h2]
    have hrhs :
        (∫ r in Ioo (0 : ℝ) 1, (2 * π : ℂ) * (r : ℂ) * ξ * g (ξ * ((r : ℂ) ^ 2)) ∂volume) =
          ∫ r in (0 : ℝ)..1, (2 * π : ℂ) * (r : ℂ) * ξ * g (ξ * ((r : ℂ) ^ 2)) := by
      rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rw [hlhs, hrhs]
    have hscale := intervalIntegral.smul_integral_comp_mul_left (c := ‖ξ‖)
      (f := fun r : ℝ => (2 * π : ℂ) * (r : ℂ) / starRingEnd ℂ ξ * g (((r : ℂ) ^ 2) / starRingEnd ℂ ξ))
      (a := 0) (b := 1)
    simp only [mul_zero, mul_one] at hscale
    rw [← hscale, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Complex.real_smul]
    have hsq : ((‖ξ‖ : ℂ) ^ 2) = ξ * starRingEnd ℂ ξ := by
      have h := (mul_starRingEnd_eq_sq_norm ξ).symm
      simpa using h
    have h1 : (((‖ξ‖ * t : ℝ) : ℂ) ^ 2) / starRingEnd ℂ ξ = ξ * ((t : ℂ) ^ 2) := by
      push_cast
      rw [mul_pow, hsq]
      field_simp [hξ_conj_ne]
    rw [h1]
    push_cast
    calc
      (‖ξ‖ : ℂ) * ((2 * π : ℂ) * ((‖ξ‖ : ℂ) * (t : ℂ)) / starRingEnd ℂ ξ * g (ξ * (t : ℂ) ^ 2))
        = (2 * π : ℂ) * (t : ℂ) * (((‖ξ‖ : ℂ) ^ 2) / starRingEnd ℂ ξ) * g (ξ * (t : ℂ) ^ 2) := by ring
      _ = (2 * π : ℂ) * (t : ℂ) * ξ * g (ξ * (t : ℂ) ^ 2) := by
          rw [hsq, mul_div_cancel_right₀ _ hξ_conj_ne]

lemma integral_canonicalSol_mul_conj_holomorphic {u : ℂ → ℂ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Metric.ball (0 : ℂ) 1)))
    {M : ℝ} (hu_bdd : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖u ζ‖ ≤ M)
    {g : ℂ → ℂ} {R₀ : ℝ} (hR₀ : 1 < R₀) (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R₀)) :
    ∫ z in Metric.ball (0 : ℂ) 1, canonicalSol u z * starRingEnd ℂ (g z) ∂volume = 0 := by
  set μ : Measure ℂ := volume.restrict (Metric.ball (0 : ℂ) 1)
  have hg_cont : ContinuousOn g (Metric.closedBall (0 : ℂ) 1) :=
    hg.continuousOn.mono (Metric.closedBall_subset_ball hR₀)
  obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg_cont
  have hMg_pos : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ max Mg 0 :=
    fun z hz => (hMg z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _)
  have hg_meas : AEStronglyMeasurable g μ :=
    (hg_cont.mono Metric.ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  let K : ℂ → ℂ → ℂ := fun z ξ =>
    ((1 - ((‖ξ‖ : ℝ) ^ 2 : ℂ)) * u ξ) / ((1 - starRingEnd ℂ ξ * z) * (ξ - z)) * starRingEnd ℂ (g z)
  have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
    refine Integrable.mono' (integrable_prod_norm_sub_inv.const_mul (2 * max M 0 * max Mg 0)) ?_ ?_
    · have hmeas_z : AEStronglyMeasurable (fun p : ℂ × ℂ => starRingEnd ℂ (g p.1)) (μ.prod μ) :=
        Complex.continuous_conj.comp_aestronglyMeasurable
          (hg_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
      have hmeas_u : AEStronglyMeasurable (fun p : ℂ × ℂ => u p.2) (μ.prod μ) :=
        hu_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      have hm_fac : Measurable (fun p : ℂ × ℂ =>
          (1 - ((‖p.2‖ : ℝ) ^ 2 : ℂ)) / ((1 - starRingEnd ℂ p.2 * p.1) * (p.2 - p.1))) := by
        refine Measurable.div ?_ ?_
        · have hcont_num : Continuous (fun p : ℂ × ℂ => (1 : ℂ) - ((‖p.2‖ : ℝ) ^ 2 : ℂ)) := by fun_prop
          exact hcont_num.measurable
        · exact (measurable_const.sub ((Complex.continuous_conj.measurable.comp measurable_snd).mul measurable_fst)).mul
            (measurable_snd.sub measurable_fst)
      have h1 : AEStronglyMeasurable (fun p : ℂ × ℂ =>
          ((1 - ((‖p.2‖ : ℝ) ^ 2 : ℂ)) * u p.2) / ((1 - starRingEnd ℂ p.2 * p.1) * (p.2 - p.1))) (μ.prod μ) := by
        have heq : (fun p : ℂ × ℂ =>
            ((1 - ((‖p.2‖ : ℝ) ^ 2 : ℂ)) * u p.2) / ((1 - starRingEnd ℂ p.2 * p.1) * (p.2 - p.1))) =
            fun p : ℂ × ℂ => ((1 - ((‖p.2‖ : ℝ) ^ 2 : ℂ)) / ((1 - starRingEnd ℂ p.2 * p.1) * (p.2 - p.1))) * u p.2 := by
          ext p; ring
        rw [heq]
        exact hm_fac.aestronglyMeasurable.mul hmeas_u
      exact h1.mul hmeas_z
    · have hmem_prod : ∀ᵐ p : ℂ × ℂ ∂(μ.prod μ), p ∈ Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1 := by
        dsimp [μ]
        rw [Measure.prod_restrict]
        exact ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)
      filter_upwards [hmem_prod] with p hp
      have hp1 : ‖p.1‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hp.1
      have hp2 : ‖p.2‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hp.2
      have h1ξ_pos : 0 < 1 - ‖p.2‖ := sub_pos.mpr hp2
      have hden_ge : 1 - ‖p.2‖ ≤ ‖1 - starRingEnd ℂ p.2 * p.1‖ := by
        have := norm_one_sub_mul_ge (a := starRingEnd ℂ p.2) (b := p.1)
          (by simpa [Complex.norm_conj] using hp2) hp1
        simpa [Complex.norm_conj] using this
      have hnum_le : ‖(1 : ℂ) - ((‖p.2‖ : ℝ) ^ 2 : ℂ)‖ ≤ 2 * (1 - ‖p.2‖) := by
        have hreal : ((1 : ℂ) - ((‖p.2‖ : ℝ) ^ 2 : ℂ)) = ((1 - ‖p.2‖ ^ 2 : ℝ) : ℂ) := by
          push_cast; ring
        rw [hreal, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by nlinarith [norm_nonneg p.2, hp2])]
        nlinarith [norm_nonneg p.2, hp2]
      have hratio : ‖(1 : ℂ) - ((‖p.2‖ : ℝ) ^ 2 : ℂ)‖ * ‖1 - starRingEnd ℂ p.2 * p.1‖⁻¹ ≤ 2 := by
        calc ‖(1 : ℂ) - ((‖p.2‖ : ℝ) ^ 2 : ℂ)‖ * ‖1 - starRingEnd ℂ p.2 * p.1‖⁻¹
            ≤ (2 * (1 - ‖p.2‖)) * (1 - ‖p.2‖)⁻¹ :=
              mul_le_mul hnum_le (inv_anti₀ h1ξ_pos hden_ge) (inv_nonneg.mpr (norm_nonneg _)) (by linarith)
          _ = 2 := by field_simp [h1ξ_pos.ne']
      simp only [Function.uncurry, K, norm_mul, norm_inv, Complex.norm_conj, div_eq_mul_inv,
        mul_inv, mul_comm ‖1 - starRingEnd ℂ p.2 * p.1‖⁻¹]
      calc ‖(1 : ℂ) - ((‖p.2‖ : ℝ) ^ 2 : ℂ)‖ * ‖u p.2‖ * (‖p.2 - p.1‖⁻¹ * ‖1 - starRingEnd ℂ p.2 * p.1‖⁻¹) * ‖g p.1‖
          = (‖(1 : ℂ) - ((‖p.2‖ : ℝ) ^ 2 : ℂ)‖ * ‖1 - starRingEnd ℂ p.2 * p.1‖⁻¹) * ‖u p.2‖ * ‖g p.1‖ * ‖p.2 - p.1‖⁻¹ := by ring
        _ ≤ 2 * max M 0 * max Mg 0 * ‖p.2 - p.1‖⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (norm_nonneg _))
            exact mul_le_mul (mul_le_mul hratio ((hu_bdd p.2 hp.2).trans (le_max_left _ _))
              (norm_nonneg _) zero_le_two) (hMg_pos p.1 hp.1) (norm_nonneg _) (by positivity)
  have hswap := integral_integral_swap hK_int
  calc
    ∫ z in Metric.ball (0 : ℂ) 1, canonicalSol u z * starRingEnd ℂ (g z) ∂volume
      = ∫ z in Metric.ball (0 : ℂ) 1,
          (-(π : ℂ)⁻¹) * ∫ ξ in Metric.ball (0 : ℂ) 1, K z ξ ∂volume ∂volume := by
          refine setIntegral_congr_fun measurableSet_ball fun z _ => ?_
          rw [canonicalSol, mul_assoc, ← integral_mul_const]
    _ = -(π : ℂ)⁻¹ * ∫ z in Metric.ball (0 : ℂ) 1, ∫ ξ in Metric.ball (0 : ℂ) 1, K z ξ ∂volume ∂volume :=
          integral_const_mul _ _
    _ = -(π : ℂ)⁻¹ * ∫ ξ in Metric.ball (0 : ℂ) 1, ∫ z in Metric.ball (0 : ℂ) 1, K z ξ ∂volume ∂volume := by
          rw [hswap]
    _ = -(π : ℂ)⁻¹ * ∫ ξ in Metric.ball (0 : ℂ) 1, (0 : ℂ) ∂volume := by
          congr 1
          refine setIntegral_congr_fun measurableSet_ball fun ξ hξ => ?_
          have hξ_norm : ‖ξ‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hξ
          have hker : ∀ᵐ z ∂(volume.restrict (Metric.ball (0 : ℂ) 1)),
              K z ξ = u ξ *
                (((1 : ℂ) / (ξ - z) - starRingEnd ℂ ξ / (1 - starRingEnd ℂ ξ * z)) * starRingEnd ℂ (g z)) := by
            have hne : ({ξ}ᶜ : Set ℂ) ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton ξ)
            filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hne] with z hz hzξ
            have hz_norm : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
            have h1zξ : 1 - starRingEnd ℂ ξ * z ≠ 0 := by
              intro h0
              have h1 : 1 - ‖ξ‖ ≤ ‖1 - starRingEnd ℂ ξ * z‖ := by
                have := norm_one_sub_mul_ge (a := starRingEnd ℂ ξ) (b := z)
                  (by simpa [Complex.norm_conj] using hξ_norm) hz_norm
                simpa [Complex.norm_conj] using this
              rw [h0, norm_zero] at h1
              linarith
            have hξz : ξ - z ≠ 0 := sub_ne_zero.mpr (by simpa [eq_comm] using hzξ)
            have hsq : ((‖ξ‖ : ℂ) ^ 2) = starRingEnd ℂ ξ * ξ := by
              have h := (starRingEnd_mul_self_eq_sq_norm ξ).symm
              simpa using h
            dsimp [K]
            rw [hsq]
            field_simp [h1zξ, hξz]
            ring
          rw [integral_congr_ae hker, integral_const_mul,
            integral_kernel_holomorphic_eq_zero hR₀ hg hξ, mul_zero]
    _ = 0 := by simp

lemma tendsto_integral_norm_sub_comp_smul {h : ℂ → ℂ}
    (hh : IntegrableOn h (Metric.ball (0 : ℂ) 1) volume) :
    Filter.Tendsto
      (fun n : ℕ => ∫ z in Metric.ball (0 : ℂ) 1,
        ‖h ((1 - 1 / ((n : ℝ) + 2)) • z) - h z‖ ∂volume)
      Filter.atTop (𝓝 0) := by
  let f : ℂ → ℂ := (Metric.ball (0 : ℂ) 1).indicator h
  have hf_int : Integrable f volume := (integrable_indicator_iff measurableSet_ball).mpr hh
  have hf_mem : MemLp f 1 volume := memLp_one_iff_integrable.mpr hf_int
  let rseq : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hr_ge : ∀ n : ℕ, 1 / 2 ≤ rseq n := fun n => by
    dsimp [rseq]
    have h1 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h1
    linarith
  have hr_lt : ∀ n : ℕ, rseq n < 1 := fun n => by
    dsimp [rseq]
    have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hr_pos : ∀ n : ℕ, 0 < rseq n := fun n => by linarith [hr_ge n]
  have hr_lim : Filter.Tendsto rseq Filter.atTop (𝓝 1) := by
    dsimp [rseq]
    have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub h0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ 6 * δ < ε := ⟨ε / 7, by positivity, by linarith⟩
  have hδ_ne : (ENNReal.ofReal δ : ℝ≥0∞) ≠ 0 := (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  obtain ⟨φ, hφ_supp, hφ_eLp, hφ_cont, _⟩ :=
    hf_mem.exists_hasCompactSupport_eLpNorm_sub_le (p := 1) (by simp) hδ_ne
  have hφ_int_diff : ∫ z : ℂ, ‖f z - φ z‖ ∂volume ≤ δ := by
    have h1 : Integrable (fun z => f z - φ z) volume :=
      hf_int.sub (hφ_cont.integrable_of_hasCompactSupport hφ_supp)
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => norm_nonneg _)
      h1.norm.aestronglyMeasurable]
    have heLp : eLpNorm (f - φ) 1 volume = ∫⁻ z, ENNReal.ofReal ‖f z - φ z‖ ∂volume := by
      rw [eLpNorm_one_eq_lintegral_enorm]
      congr 1; ext z; simp
    rw [← heLp]
    calc (eLpNorm (f - φ) 1 volume).toReal
        ≤ (ENNReal.ofReal δ).toReal := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hφ_eLp
      _ = δ := ENNReal.toReal_ofReal hδ_pos.le
  obtain ⟨Kφ, hKφ⟩ := hφ_cont.bounded_above_of_compact_support hφ_supp
  have hφ_lim : Filter.Tendsto
      (fun n : ℕ => ∫ z in Metric.ball (0 : ℂ) 1, ‖φ (rseq n • z) - φ z‖ ∂volume)
      Filter.atTop (𝓝 0) := by
    have h0 : (∫ _ in Metric.ball (0 : ℂ) 1, (0 : ℝ) ∂volume) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun _ => 2 * max Kφ 0) ?_ ?_ ?_ ?_
    · intro n
      exact ((hφ_cont.comp (continuous_const_smul (rseq n))).sub hφ_cont).norm.aestronglyMeasurable.restrict
    · exact integrableOn_const (C := 2 * max Kφ 0) (hs := measure_ball_lt_top.ne)
    · intro n
      filter_upwards with z
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      calc ‖φ (rseq n • z) - φ z‖ ≤ ‖φ (rseq n • z)‖ + ‖φ z‖ := norm_sub_le _ _
        _ ≤ max Kφ 0 + max Kφ 0 := add_le_add ((hKφ _).trans (le_max_left _ _)) ((hKφ _).trans (le_max_left _ _))
        _ = 2 * max Kφ 0 := by ring
    · filter_upwards with z
      have hpt : Filter.Tendsto (fun n : ℕ => rseq n • z) Filter.atTop (𝓝 z) := by
        simpa using (hr_lim.smul_const z)
      have hsub : Filter.Tendsto (fun n : ℕ => φ (rseq n • z) - φ z) Filter.atTop (𝓝 (φ z - φ z)) :=
        (hφ_cont.continuousAt.tendsto.comp hpt).sub tendsto_const_nhds
      simpa [sub_self] using hsub.norm
  rw [Metric.tendsto_atTop] at hφ_lim
  obtain ⟨N, hN⟩ := hφ_lim δ hδ_pos
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hn_φ : ‖∫ z in Metric.ball (0 : ℂ) 1, ‖φ (rseq n • z) - φ z‖ ∂volume‖ < δ := by
    simpa [Real.dist_eq, sub_zero] using hN n hn
  have hn_φ' : ∫ z in Metric.ball (0 : ℂ) 1, ‖φ (rseq n • z) - φ z‖ ∂volume < δ :=
    (le_abs_self _).trans_lt hn_φ
  have hnorm_nonneg : 0 ≤ ∫ z in Metric.ball (0 : ℂ) 1, ‖h (rseq n • z) - h z‖ ∂volume :=
    integral_nonneg fun _ => norm_nonneg _
  rw [abs_of_nonneg hnorm_nonneg]
  have hh_comp_int : IntegrableOn (fun z : ℂ => h (rseq n • z)) (Metric.ball (0 : ℂ) 1) volume := by
    have hcomp : Integrable (fun z : ℂ => f (rseq n • z)) volume :=
      (integrable_comp_smul_iff volume f (hr_pos n).ne').mpr hf_int
    refine hcomp.integrableOn.congr_fun (fun z hz => ?_) measurableSet_ball
    have hmem : rseq n • z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hr_pos n)]
      rw [Metric.mem_ball, dist_zero_right] at hz
      nlinarith [hr_pos n, hr_lt n, norm_nonneg z]
    dsimp [f]
    rw [← Complex.real_smul, indicator_of_mem hmem]
  have h1_int : IntegrableOn (fun z => ‖f (rseq n • z) - φ (rseq n • z)‖) (Metric.ball (0 : ℂ) 1) volume :=
    (((integrable_comp_smul_iff volume f (hr_pos n).ne').mpr hf_int).sub
      ((integrable_comp_smul_iff volume φ (hr_pos n).ne').mpr
        (hφ_cont.integrable_of_hasCompactSupport hφ_supp))).norm.integrableOn
  have h2_int : IntegrableOn (fun z => ‖φ (rseq n • z) - φ z‖) (Metric.ball (0 : ℂ) 1) volume :=
    (((hφ_cont.comp (continuous_const_smul (rseq n))).sub hφ_cont).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall |>.norm
  have h3_int : IntegrableOn (fun z => ‖φ z - f z‖) (Metric.ball (0 : ℂ) 1) volume :=
    ((hφ_cont.integrable_of_hasCompactSupport hφ_supp).sub hf_int).norm.integrableOn
  have h_sum_le :
      (∫ z in Metric.ball (0 : ℂ) 1, ‖h (rseq n • z) - h z‖ ∂volume) ≤
        (∫ z in Metric.ball (0 : ℂ) 1, ‖f (rseq n • z) - φ (rseq n • z)‖ ∂volume) +
          (∫ z in Metric.ball (0 : ℂ) 1, ‖φ (rseq n • z) - φ z‖ ∂volume) +
            (∫ z in Metric.ball (0 : ℂ) 1, ‖φ z - f z‖ ∂volume) := by
    have hsub1 : (∫ z in Metric.ball (0 : ℂ) 1, ‖h (rseq n • z) - h z‖ ∂volume) ≤
        ∫ z in Metric.ball (0 : ℂ) 1,
          (‖f (rseq n • z) - φ (rseq n • z)‖ + ‖φ (rseq n • z) - φ z‖ + ‖φ z - f z‖) ∂volume := by
      refine integral_mono_ae (hh_comp_int.sub hh).norm ((h1_int.add h2_int).add h3_int) ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have hmem : rseq n • z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hr_pos n)]
        rw [Metric.mem_ball, dist_zero_right] at hz
        nlinarith [hr_lt n, norm_nonneg z]
      have hf1 : f z = h z := indicator_of_mem hz h
      have hf2 : f (rseq n • z) = h (rseq n • z) := indicator_of_mem hmem h
      rw [← hf1, ← hf2]
      calc ‖f (rseq n • z) - f z‖
          = ‖(f (rseq n • z) - φ (rseq n • z)) + ((φ (rseq n • z) - φ z) + (φ z - f z))‖ := by ring_nf
        _ ≤ ‖f (rseq n • z) - φ (rseq n • z)‖ + ‖(φ (rseq n • z) - φ z) + (φ z - f z)‖ := norm_add_le _ _
        _ ≤ ‖f (rseq n • z) - φ (rseq n • z)‖ + (‖φ (rseq n • z) - φ z‖ + ‖φ z - f z‖) := by
            gcongr; exact norm_add_le _ _
        _ = _ := by ring
    have hadd1 : (∫ z in Metric.ball (0 : ℂ) 1,
        (‖f (rseq n • z) - φ (rseq n • z)‖ + ‖φ (rseq n • z) - φ z‖ + ‖φ z - f z‖) ∂volume) =
        (∫ z in Metric.ball (0 : ℂ) 1, (‖f (rseq n • z) - φ (rseq n • z)‖ + ‖φ (rseq n • z) - φ z‖) ∂volume) +
          ∫ z in Metric.ball (0 : ℂ) 1, ‖φ z - f z‖ ∂volume :=
      integral_add (h1_int.add h2_int) h3_int
    have hadd2 : (∫ z in Metric.ball (0 : ℂ) 1,
        (‖f (rseq n • z) - φ (rseq n • z)‖ + ‖φ (rseq n • z) - φ z‖) ∂volume) =
        (∫ z in Metric.ball (0 : ℂ) 1, ‖f (rseq n • z) - φ (rseq n • z)‖ ∂volume) +
          ∫ z in Metric.ball (0 : ℂ) 1, ‖φ (rseq n • z) - φ z‖ ∂volume :=
      integral_add h1_int h2_int
    linarith [hsub1, hadd1, hadd2]
  have hterm1 : (∫ z in Metric.ball (0 : ℂ) 1, ‖f (rseq n • z) - φ (rseq n • z)‖ ∂volume) ≤ 4 * δ := by
    have hcomp_full : Integrable (fun z : ℂ => ‖f (rseq n • z) - φ (rseq n • z)‖) volume :=
      (((integrable_comp_smul_iff volume f (hr_pos n).ne').mpr hf_int).sub
        ((integrable_comp_smul_iff volume φ (hr_pos n).ne').mpr
          (hφ_cont.integrable_of_hasCompactSupport hφ_supp))).norm
    have hmono := setIntegral_le_integral (s := Metric.ball (0 : ℂ) 1) hcomp_full
      (Eventually.of_forall fun _ => norm_nonneg _)
    have hsmul : (∫ z : ℂ, ‖f (rseq n • z) - φ (rseq n • z)‖ ∂volume) =
        (rseq n ^ 2)⁻¹ * ∫ w : ℂ, ‖f w - φ w‖ ∂volume := by
      have := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ)
        (fun w : ℂ => ‖f w - φ w‖) (rseq n) (hR := (hr_pos n).le)
      simpa [Complex.finrank_real_complex, smul_eq_mul] using this
    rw [hsmul] at hmono
    have hr_sq : (rseq n ^ 2)⁻¹ ≤ 4 := by
      have h14 : (1 / 4 : ℝ) ≤ rseq n ^ 2 := by nlinarith [hr_ge n]
      calc (rseq n ^ 2)⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := inv_anti₀ (by positivity) h14
        _ = 4 := by norm_num
    have hint_nonneg : 0 ≤ ∫ w : ℂ, ‖f w - φ w‖ ∂volume := integral_nonneg fun _ => norm_nonneg _
    calc (∫ z in Metric.ball (0 : ℂ) 1, ‖f (rseq n • z) - φ (rseq n • z)‖ ∂volume)
        ≤ (rseq n ^ 2)⁻¹ * ∫ w : ℂ, ‖f w - φ w‖ ∂volume := hmono
      _ ≤ 4 * δ := mul_le_mul hr_sq hφ_int_diff hint_nonneg (by norm_num)
  have hterm3 : (∫ z in Metric.ball (0 : ℂ) 1, ‖φ z - f z‖ ∂volume) ≤ δ := by
    have hcomp_full : Integrable (fun z : ℂ => ‖φ z - f z‖) volume :=
      ((hφ_cont.integrable_of_hasCompactSupport hφ_supp).sub hf_int).norm
    have hmono := setIntegral_le_integral (s := Metric.ball (0 : ℂ) 1) hcomp_full
      (Eventually.of_forall fun _ => norm_nonneg _)
    have hsym : (∫ z : ℂ, ‖φ z - f z‖ ∂volume) = ∫ z : ℂ, ‖f z - φ z‖ ∂volume := by
      congr 1; ext z; exact norm_sub_rev _ _
    rw [hsym] at hmono
    exact hmono.trans hφ_int_diff
  linarith

lemma part3_ortho {u : ℂ → ℂ}
    (hu_c1 : ContDiffOn ℝ 1 u (Metric.ball (0 : ℂ) 1))
    {M : ℝ} (hu_bdd : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ‖u ζ‖ ≤ M)
    {h : ℂ → ℂ} (hh_hol : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1))
    (hh_l2 : MemLp h 2 (volume.restrict (Metric.ball (0 : ℂ) 1))) :
    ∫ z in Metric.ball (0 : ℂ) 1, canonicalSol u z * starRingEnd ℂ (h z) ∂volume = 0 := by
  have hu_meas : AEStronglyMeasurable u (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
    hu_c1.continuousOn.aestronglyMeasurable measurableSet_ball
  have hcs_cont : ContinuousOn (canonicalSol u) (Metric.ball (0 : ℂ) 1) :=
    fun z hz => (part2_dbar hu_c1 hu_bdd hz).1.continuousAt.continuousWithinAt
  have hcs_meas : AEStronglyMeasurable (canonicalSol u) (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
    hcs_cont.aestronglyMeasurable measurableSet_ball
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) 1)) :=
    ⟨by simp [measure_ball_lt_top]⟩
  have hh_int : IntegrableOn h (Metric.ball (0 : ℂ) 1) volume :=
    hh_l2.integrable (by norm_num)
  let rseq : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hr_pos : ∀ n : ℕ, 0 < rseq n := fun n => by
    dsimp [rseq]
    have h1 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h1
    linarith
  have hr_lt : ∀ n : ℕ, rseq n < 1 := fun n => by
    dsimp [rseq]
    have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hzero_n : ∀ n : ℕ,
      ∫ z in Metric.ball (0 : ℂ) 1, canonicalSol u z * starRingEnd ℂ (h (rseq n • z)) ∂volume = 0 := by
    intro n
    have hR₀ : 1 < (rseq n)⁻¹ := (one_lt_inv₀ (hr_pos n)).mpr (hr_lt n)
    have hg_hol : DifferentiableOn ℂ (fun z : ℂ => h (rseq n • z)) (Metric.ball (0 : ℂ) (rseq n)⁻¹) := by
      intro z hz
      have hmem : rseq n • z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hr_pos n)]
        rw [Metric.mem_ball, dist_zero_right] at hz
        calc rseq n * ‖z‖ < rseq n * (rseq n)⁻¹ := mul_lt_mul_of_pos_left hz (hr_pos n)
          _ = 1 := mul_inv_cancel₀ (hr_pos n).ne'
      have hdiff_h : DifferentiableAt ℂ h (rseq n • z) :=
        hh_hol.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)
      have hdiff_smul : DifferentiableAt ℂ (fun w : ℂ => (rseq n : ℂ) * w) z :=
        (differentiableAt_id.const_mul _)
      have heq : (fun w : ℂ => h (rseq n • w)) = fun w => h ((rseq n : ℂ) * w) := by
        ext w; simp [Complex.real_smul]
      rw [heq]
      exact (hdiff_h.comp z hdiff_smul).differentiableWithinAt
    exact integral_canonicalSol_mul_conj_holomorphic hu_meas hu_bdd hR₀ hg_hol
  have hbound_norm : ∀ n : ℕ,
      ‖∫ z in Metric.ball (0 : ℂ) 1, canonicalSol u z * starRingEnd ℂ (h z) ∂volume‖ ≤
        (8 * max M 0) * ∫ z in Metric.ball (0 : ℂ) 1, ‖h (rseq n • z) - h z‖ ∂volume := by
    intro n
    have hh_comp_cont : ContinuousOn (fun z => h (rseq n • z)) (Metric.ball (0 : ℂ) 1) := by
      intro z hz
      have hmem : rseq n • z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hr_pos n)]
        rw [Metric.mem_ball, dist_zero_right] at hz
        nlinarith [hr_lt n, norm_nonneg z]
      exact ((hh_hol.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hmem)).comp
        (continuous_const_smul (rseq n)).continuousAt).continuousWithinAt
    have hh_comp_int : IntegrableOn (fun z => h (rseq n • z)) (Metric.ball (0 : ℂ) 1) volume := by
      have hcont_cl : ContinuousOn (fun z => h (rseq n • z)) (Metric.closedBall (0 : ℂ) 1) := by
        intro z hz
        have hmem : rseq n • z ∈ Metric.ball (0 : ℂ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hr_pos n)]
          rw [Metric.mem_closedBall, dist_zero_right] at hz
          nlinarith [hr_pos n, hr_lt n, norm_nonneg z]
        exact ((hh_hol.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hmem)).comp
          (continuous_const_smul (rseq n)).continuousAt).continuousWithinAt
      exact (hcont_cl.integrableOn_compact (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
    have hint1 : IntegrableOn (fun z => canonicalSol u z * starRingEnd ℂ (h z))
        (Metric.ball (0 : ℂ) 1) volume := by
      refine Integrable.mono' (hh_int.norm.const_mul (8 * max M 0)) ?_ ?_
      · exact hcs_meas.mul (Complex.continuous_conj.comp_aestronglyMeasurable hh_int.1)
      · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right (norm_canonicalSol_le hu_meas hu_bdd hz) (norm_nonneg _)
    have hint2 : IntegrableOn (fun z => canonicalSol u z * starRingEnd ℂ (h (rseq n • z)))
        (Metric.ball (0 : ℂ) 1) volume := by
      refine Integrable.mono' (hh_comp_int.norm.const_mul (8 * max M 0)) ?_ ?_
      · exact hcs_meas.mul (Complex.continuous_conj.comp_aestronglyMeasurable hh_comp_int.1)
      · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right (norm_canonicalSol_le hu_meas hu_bdd hz) (norm_nonneg _)
    have heq :
        (∫ z in Metric.ball (0 : ℂ) 1, canonicalSol u z * starRingEnd ℂ (h z) ∂volume) =
          ∫ z in Metric.ball (0 : ℂ) 1,
            canonicalSol u z * (starRingEnd ℂ (h z) - starRingEnd ℂ (h (rseq n • z))) ∂volume := by
      have hsub := integral_sub hint1 hint2
      rw [hzero_n n, sub_zero] at hsub
      rw [← hsub]
      congr 1
      ext z
      ring
    rw [heq]
    have hint_diff : IntegrableOn (fun z => 8 * max M 0 * ‖h (rseq n • z) - h z‖)
        (Metric.ball (0 : ℂ) 1) volume := (hh_comp_int.sub hh_int).norm.const_mul _
    calc ‖∫ z in Metric.ball (0 : ℂ) 1,
            canonicalSol u z * (starRingEnd ℂ (h z) - starRingEnd ℂ (h (rseq n • z))) ∂volume‖
        ≤ ∫ z in Metric.ball (0 : ℂ) 1, 8 * max M 0 * ‖h (rseq n • z) - h z‖ ∂volume := by
          refine norm_integral_le_of_norm_le hint_diff ?_
          filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
          rw [norm_mul, ← map_sub, Complex.norm_conj, norm_sub_rev]
          exact mul_le_mul_of_nonneg_right (norm_canonicalSol_le hu_meas hu_bdd hz) (norm_nonneg _)
      _ = (8 * max M 0) * ∫ z in Metric.ball (0 : ℂ) 1, ‖h (rseq n • z) - h z‖ ∂volume :=
          integral_const_mul _ _
  have htend : Filter.Tendsto
      (fun n : ℕ => (8 * max M 0) * ∫ z in Metric.ball (0 : ℂ) 1, ‖h (rseq n • z) - h z‖ ∂volume)
      Filter.atTop (𝓝 0) := by
    convert (tendsto_integral_norm_sub_comp_smul hh_int).const_mul (8 * max M 0) using 2
    simp
  have hle0 : ‖∫ z in Metric.ball (0 : ℂ) 1, canonicalSol u z * starRingEnd ℂ (h z) ∂volume‖ ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound_norm
  exact norm_le_zero_iff.mp hle0

end OMA.P_mo_443003

theorem OMA.solution : type_of% @OMA.S_mo_443003.main := by
  intro u hu_c1 ⟨M, hu_bdd⟩
  have hu_meas : MeasureTheory.AEStronglyMeasurable u
      (MeasureTheory.volume.restrict (Metric.ball (0 : ℂ) 1)) :=
    hu_c1.continuousOn.aestronglyMeasurable measurableSet_ball
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    exact OMA.P_mo_443003.part1_identity hu_meas hu_bdd hz
  · intro z hz
    exact OMA.P_mo_443003.part2_dbar hu_c1 hu_bdd hz
  · intro h hh_hol hh_l2
    exact OMA.P_mo_443003.part3_ortho hu_c1 hu_bdd hh_hol hh_l2


