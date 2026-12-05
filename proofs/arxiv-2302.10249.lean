import OMAStatements.S_arxiv_2302_10249
import Mathlib

open MeasureTheory
open scoped ENNReal

namespace OMA.S_arxiv_2302_10249

lemma renyiMoment_of_ac {α : Type} [MeasurableSpace α] (r : ℝ) (μ ν : Measure α)
    (h : μ ≪ ν) : renyiMoment r μ ν = ∫⁻ x, μ.rnDeriv ν x ^ r ∂ν := by
  unfold renyiMoment
  rw [if_pos h]

lemma renyiMoment_of_not_ac {α : Type} [MeasurableSpace α] (r : ℝ) (μ ν : Measure α)
    (h : ¬ μ ≪ ν) : renyiMoment r μ ν = ⊤ := by
  unfold renyiMoment
  rw [if_neg h]

lemma renyiMoment_ne_zero {α : Type} [MeasurableSpace α] (r : ℝ) (hr : 0 < r)
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    renyiMoment r μ ν ≠ 0 := by
  by_cases h : μ ≪ ν
  · rw [renyiMoment_of_ac r μ ν h]
    intro h0
    have hmeas : Measurable (fun x => μ.rnDeriv ν x ^ r) :=
      (Measure.measurable_rnDeriv μ ν).pow_const r
    rw [lintegral_eq_zero_iff hmeas] at h0
    have h1 : μ.rnDeriv ν =ᵐ[ν] 0 := by
      filter_upwards [h0] with x hx
      have hx' : μ.rnDeriv ν x ^ r = 0 := hx
      rw [ENNReal.rpow_eq_zero_iff_of_pos hr] at hx'
      simpa using hx'
    have h2 : ∫⁻ x, μ.rnDeriv ν x ∂ν = 0 := by
      rw [lintegral_congr_ae h1]
      simp
    rw [Measure.lintegral_rnDeriv h] at h2
    simp at h2
  · rw [renyiMoment_of_not_ac r μ ν h]
    exact ENNReal.top_ne_zero

lemma key {α : Type} [MeasurableSpace α] (μ ν π : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    (q l : ℝ) (hq : 1 < q) (hl0 : 0 < l) (hl1 : l < 1) :
    renyiMoment q μ π ≤
      renyiMoment (q / l) μ ν ^ l * renyiMoment ((q - l) / (1 - l)) ν π ^ (1 - l) := by
  have hr1 : 0 < q / l := div_pos (by linarith) hl0
  have hr2 : 0 < (q - l) / (1 - l) := div_pos (by linarith) (by linarith)
  have hl1' : 0 < 1 - l := by linarith
  by_cases hμν : μ ≪ ν
  swap
  · rw [renyiMoment_of_not_ac _ μ ν hμν, ENNReal.top_rpow_of_pos hl0, ENNReal.top_mul]
    · exact le_top
    · rw [Ne, ENNReal.rpow_eq_zero_iff_of_pos hl1']
      exact renyiMoment_ne_zero _ hr2 ν π
  by_cases hνπ : ν ≪ π
  swap
  · rw [renyiMoment_of_not_ac _ ν π hνπ, ENNReal.top_rpow_of_pos hl1', ENNReal.mul_top]
    · exact le_top
    · rw [Ne, ENNReal.rpow_eq_zero_iff_of_pos hl0]
      exact renyiMoment_ne_zero _ hr1 μ ν
  have hμπ : μ ≪ π := hμν.trans hνπ
  rw [renyiMoment_of_ac _ μ π hμπ, renyiMoment_of_ac _ μ ν hμν, renyiMoment_of_ac _ ν π hνπ]
  have hfm : Measurable (μ.rnDeriv ν) := Measure.measurable_rnDeriv μ ν
  have hgm : Measurable (ν.rnDeriv π) := Measure.measurable_rnDeriv ν π
  -- Step 1: change of measure
  have e1 : ∫⁻ x, μ.rnDeriv π x ^ q ∂π
      = ∫⁻ x, (μ.rnDeriv ν x ^ q * ν.rnDeriv π x ^ (q - 1)) ∂ν := by
    have h1 : ∫⁻ x, (μ.rnDeriv ν x ^ q * ν.rnDeriv π x ^ (q - 1)) ∂ν
        = ∫⁻ x, ν.rnDeriv π x * (μ.rnDeriv ν x ^ q * ν.rnDeriv π x ^ (q - 1)) ∂π := by
      rw [lintegral_rnDeriv_mul hνπ]
      exact ((hfm.pow_const _).mul (hgm.pow_const _)).aemeasurable
    rw [h1]
    apply lintegral_congr_ae
    filter_upwards [Measure.rnDeriv_mul_rnDeriv (κ := π) hμν] with x hx
    rw [← hx, Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ q)]
    have h2 : ν.rnDeriv π x ^ q = ν.rnDeriv π x ^ (q - 1) * ν.rnDeriv π x := by
      conv_lhs => rw [show q = (q - 1) + 1 by ring]
      rw [ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num), ENNReal.rpow_one]
    rw [h2]
    ring
  -- Step 3: change of measure for the second factor
  have e3 : ∫⁻ x, ν.rnDeriv π x ^ ((q - 1) * (1 / (1 - l))) ∂ν
      = ∫⁻ x, ν.rnDeriv π x ^ ((q - l) / (1 - l)) ∂π := by
    have h1 : ∫⁻ x, ν.rnDeriv π x ^ ((q - 1) * (1 / (1 - l))) ∂ν
        = ∫⁻ x, ν.rnDeriv π x * ν.rnDeriv π x ^ ((q - 1) * (1 / (1 - l))) ∂π := by
      rw [lintegral_rnDeriv_mul hνπ]
      exact (hgm.pow_const _).aemeasurable
    rw [h1]
    apply lintegral_congr_ae
    filter_upwards with x
    have hnn : (0 : ℝ) ≤ (q - 1) * (1 / (1 - l)) :=
      mul_nonneg (by linarith) (by positivity)
    have h2 : (q - l) / (1 - l) = 1 + (q - 1) * (1 / (1 - l)) := by
      field_simp
      ring
    rw [h2, ENNReal.rpow_add_of_nonneg _ _ (by norm_num) hnn, ENNReal.rpow_one]
  -- Step 2: Hoelder
  have hpq : (1 / l).HolderConjugate (1 / (1 - l)) :=
    Real.holderConjugate_one_div hl0 hl1' (by ring)
  have e2 := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hpq
    (f := fun x => μ.rnDeriv ν x ^ q) (g := fun x => ν.rnDeriv π x ^ (q - 1))
    (hfm.pow_const _).aemeasurable (hgm.pow_const _).aemeasurable
  simp only [Pi.mul_apply, ← ENNReal.rpow_mul, one_div_one_div] at e2
  rw [e3] at e2
  rw [e1]
  have h3 : q * (1 / l) = q / l := by ring
  rw [h3] at e2
  exact e2

end OMA.S_arxiv_2302_10249

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10249.main := by
  intro α _ μ ν π _ _ _ q l hq hl0 hl1
  have hk := OMA.S_arxiv_2302_10249.key μ ν π q l hq hl0 hl1
  unfold OMA.S_arxiv_2302_10249.renyi
  have h1 : ENNReal.log (OMA.S_arxiv_2302_10249.renyiMoment q μ π)
      ≤ ((l : ℝ) : EReal) * ENNReal.log (OMA.S_arxiv_2302_10249.renyiMoment (q / l) μ ν)
        + (((1 - l : ℝ)) : EReal)
          * ENNReal.log (OMA.S_arxiv_2302_10249.renyiMoment ((q - l) / (1 - l)) ν π) := by
    refine (ENNReal.log_le_log hk).trans (le_of_eq ?_)
    rw [ENNReal.log_mul_add, ENNReal.log_rpow, ENNReal.log_rpow]
  have hc : (0 : EReal) ≤ (((q - 1)⁻¹ : ℝ) : EReal) := by
    exact_mod_cast (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ q - 1))
  have r1 : (q - 1)⁻¹ * l = (q - l) / (q - 1) * (q / l - 1)⁻¹ := by
    have a1 : q - 1 ≠ 0 := by linarith
    have a2 : q - l ≠ 0 := by linarith
    have a3 : l ≠ 0 := by linarith
    have a4 : q / l - 1 = (q - l) / l := by field_simp
    rw [a4]
    field_simp
  have r2 : (q - 1)⁻¹ * (1 - l) = ((q - l) / (1 - l) - 1)⁻¹ := by
    have a1 : q - 1 ≠ 0 := by linarith
    have a2 : 1 - l ≠ 0 := by linarith
    have a4 : (q - l) / (1 - l) - 1 = (q - 1) / (1 - l) := by
      field_simp
      ring
    rw [a4]
    field_simp
  refine (mul_le_mul_of_nonneg_left h1 hc).trans (le_of_eq ?_)
  rw [EReal.left_distrib_of_nonneg_of_ne_top hc (EReal.coe_ne_top _), ← mul_assoc, ← mul_assoc,
    ← mul_assoc, ← EReal.coe_mul, ← EReal.coe_mul, r1, r2, EReal.coe_mul]
