import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
import Mathlib

open MeasureTheory Set Filter Topology

namespace H3Proof

private lemma hasDerivAt_arcsin_mul_div {τ ρ : ℝ} (hτ : 0 < τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < τ⁻¹) :
    HasDerivAt (fun x : ℝ => Real.arcsin (τ * x) / τ)
      (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹ ρ := by
  have hlt1 : τ * ρ < 1 := by
    calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ1 hτ
      _ = 1 := mul_inv_cancel₀ hτ.ne'
  have hge0 : 0 ≤ τ * ρ := mul_nonneg hτ.le hρ0
  have h1 : HasDerivAt (fun x : ℝ => τ * x) τ ρ := by
    simpa using (hasDerivAt_id ρ).const_mul τ
  have h2 := (Real.hasDerivAt_arcsin (by linarith) hlt1.ne).comp ρ h1
  have h3 := h2.div_const τ
  have heq : 1 / Real.sqrt (1 - (τ * ρ) ^ 2) * τ / τ = (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹ := by
    rw [one_div, mul_pow, mul_div_cancel_right₀ _ hτ.ne']
  simpa only [Function.comp_def, heq] using h3

private lemma integrableOn_inv_sqrt_one_sub_sq {τ a : ℝ} (hτ : 0 < τ) (ha0 : 0 ≤ a)
    (_ha : a < τ⁻¹) :
    IntegrableOn (fun ρ : ℝ => (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹) (Set.Ioo a τ⁻¹) := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
  have hcont : ContinuousOn (fun ρ : ℝ => Real.arcsin (τ * ρ) / τ) (Set.Icc a τ⁻¹) := by
    fun_prop
  have hderiv : ∀ ρ ∈ Set.Ioo a τ⁻¹,
      HasDerivAt (fun x : ℝ => Real.arcsin (τ * x) / τ)
        (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹ ρ := fun ρ hρ =>
    hasDerivAt_arcsin_mul_div hτ (ha0.trans hρ.1.le) hρ.2
  have hnonneg : ∀ ρ ∈ Set.Ioo a τ⁻¹, 0 ≤ (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹ := by
    intro ρ _; positivity
  exact intervalIntegral.integrableOn_deriv_of_nonneg hcont hderiv hnonneg

private lemma integral_inv_sqrt_one_sub_sq {τ a : ℝ} (hτ : 0 < τ) (ha0 : 0 ≤ a)
    (ha : a < τ⁻¹) :
    ∫ ρ in Set.Ioo a τ⁻¹, (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹ =
      (Real.pi / 2 - Real.arcsin (τ * a)) / τ := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ha.le]
  have hcont : ContinuousOn (fun ρ : ℝ => Real.arcsin (τ * ρ) / τ) (Set.Icc a τ⁻¹) := by
    fun_prop
  have hderiv : ∀ ρ ∈ Set.Ioo a τ⁻¹,
      HasDerivAt (fun x : ℝ => Real.arcsin (τ * x) / τ)
        (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹ ρ := fun ρ hρ =>
    hasDerivAt_arcsin_mul_div hτ (ha0.trans hρ.1.le) hρ.2
  have hint : IntervalIntegrable (fun ρ : ℝ => (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹) volume a τ⁻¹ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le]
    exact integrableOn_inv_sqrt_one_sub_sq hτ ha0 ha
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le hcont hderiv hint]
  have h1 : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτ.ne'
  rw [h1, Real.arcsin_one]
  ring

private lemma integral_rpow_Ioi {a v : ℝ} (ha : 0 < a) (hv : 0 < v) :
    ∫ r in Set.Ioi a, r ^ (-1 - v) = a ^ (-v) / v := by
  have hlt : -1 - v < -1 := by linarith
  rw [integral_Ioi_rpow_of_lt hlt ha]
  have h1 : -1 - v + 1 = -v := by ring
  rw [h1]
  ring

private lemma curved_diag_le_straight {τ v : ℝ} (hτ : 0 < τ) (hv0 : 0 < v) (hv1 : v ≤ 1) :
    let s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
    ∫ ρ in Set.Ioo s τ⁻¹, ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤
      ∫ r in Set.Ioi (3 : ℝ), r ^ (-1 - v) := by
  intro s
  let φ : ℝ → ℝ := fun r => r / Real.sqrt (1 + τ ^ 2 * r ^ 2)
  let φ' : ℝ → ℝ := fun r => (1 + τ ^ 2 * r ^ 2) ^ (-(3 : ℝ) / 2)
  have hφ_deriv : ∀ r ∈ Set.Ioi (3 : ℝ), HasDerivWithinAt φ (φ' r) (Set.Ioi 3) r := by
    intro r hr
    have hr0 : 0 < r := by linarith [Set.mem_Ioi.mp hr]
    have hpos : 0 < 1 + τ ^ 2 * r ^ 2 := by positivity
    have h1 : HasDerivAt (fun x : ℝ => 1 + τ ^ 2 * x ^ 2) (2 * τ ^ 2 * r) r := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      have hmul := hsq.const_mul (τ ^ 2)
      have hadd := hmul.const_add 1
      have heq : τ ^ 2 * (2 * r) = 2 * τ ^ 2 * r := by ring
      rwa [heq] at hadd
    have h2 : HasDerivAt (fun x : ℝ => Real.sqrt (1 + τ ^ 2 * x ^ 2))
        (τ ^ 2 * r / Real.sqrt (1 + τ ^ 2 * r ^ 2)) r := by
      have hs := h1.sqrt hpos.ne'
      have heq : 2 * τ ^ 2 * r / (2 * Real.sqrt (1 + τ ^ 2 * r ^ 2)) =
          τ ^ 2 * r / Real.sqrt (1 + τ ^ 2 * r ^ 2) := by ring
      rwa [heq] at hs
    have h3 : HasDerivAt φ
        ((1 * Real.sqrt (1 + τ ^ 2 * r ^ 2) - r * (τ ^ 2 * r / Real.sqrt (1 + τ ^ 2 * r ^ 2))) /
          (Real.sqrt (1 + τ ^ 2 * r ^ 2)) ^ 2) r :=
      (hasDerivAt_id r).div h2 (Real.sqrt_pos.mpr hpos).ne'
    have hsq : Real.sqrt (1 + τ ^ 2 * r ^ 2) ^ 2 = 1 + τ ^ 2 * r ^ 2 := Real.sq_sqrt hpos.le
    have hsqrt_ne : Real.sqrt (1 + τ ^ 2 * r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hrpow : (1 + τ ^ 2 * r ^ 2) ^ (-(3 : ℝ) / 2) =
        ((1 + τ ^ 2 * r ^ 2) * Real.sqrt (1 + τ ^ 2 * r ^ 2))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hpos.le (by norm_num),
        ← Real.rpow_neg hpos.le]
      congr 1; norm_num
    have heq : (1 * Real.sqrt (1 + τ ^ 2 * r ^ 2) -
          r * (τ ^ 2 * r / Real.sqrt (1 + τ ^ 2 * r ^ 2))) /
          (Real.sqrt (1 + τ ^ 2 * r ^ 2)) ^ 2 = φ' r := by
      simp only [φ']
      rw [hrpow, hsq]
      field_simp [hsqrt_ne, hpos.ne']
      rw [hsq]
      ring
    rw [heq] at h3
    exact h3.hasDerivWithinAt
  have hφ_inj : Set.InjOn φ (Set.Ioi 3) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
    have hy0 : 0 < y := by linarith [Set.mem_Ioi.mp hy]
    have hsq : (φ x) ^ 2 = (φ y) ^ 2 := by rw [hxy]
    simp only [φ, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + τ ^ 2 * x ^ 2),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + τ ^ 2 * y ^ 2)] at hsq
    have h1 : x ^ 2 * (1 + τ ^ 2 * y ^ 2) = y ^ 2 * (1 + τ ^ 2 * x ^ 2) := by
      rwa [div_eq_div_iff (by positivity) (by positivity)] at hsq
    have h2 : x ^ 2 = y ^ 2 := by nlinarith
    nlinarith
  have hφ_img : φ '' Set.Ioi (3 : ℝ) = Set.Ioo s τ⁻¹ := by
    ext ρ
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hr3 : 3 < r := Set.mem_Ioi.mp hr
      have hpos : 0 < 1 + τ ^ 2 * r ^ 2 := by positivity
      constructor
      · simp only [φ, s]
        rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hpos)]
        have hlt : 9 * (1 + τ ^ 2 * r ^ 2) < r ^ 2 * (1 + 9 * τ ^ 2) := by nlinarith
        have hsq : (3 * Real.sqrt (1 + τ ^ 2 * r ^ 2)) ^ 2 <
            (r * Real.sqrt (1 + 9 * τ ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hpos.le, Real.sq_sqrt (by positivity)]
          linarith
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
      · simp only [φ]
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr hpos)]
        have hlt : r ^ 2 < τ⁻¹ ^ 2 * (1 + τ ^ 2 * r ^ 2) := by
          have hmul : τ⁻¹ ^ 2 * (1 + τ ^ 2 * r ^ 2) = τ⁻¹ ^ 2 + r ^ 2 := by
            field_simp [hτ.ne']
          rw [hmul]
          have : 0 < τ⁻¹ ^ 2 := by positivity
          linarith
        have hsq : r ^ 2 < (τ⁻¹ * Real.sqrt (1 + τ ^ 2 * r ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hpos.le]; exact hlt
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    · intro hρ
      have hs0 : 0 < s := by positivity
      have hρ0 : 0 < ρ := hs0.trans hρ.1
      have h1 : 0 < 1 - τ ^ 2 * ρ ^ 2 := by
        have : τ * ρ < 1 := by
          calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
            _ = 1 := mul_inv_cancel₀ hτ.ne'
        nlinarith [mul_pos hτ hρ0]
      refine ⟨ρ / Real.sqrt (1 - τ ^ 2 * ρ ^ 2), ?_, ?_⟩
      · simp only [Set.mem_Ioi]
        rw [lt_div_iff₀ (Real.sqrt_pos.mpr h1)]
        have hsρ : s < ρ := hρ.1
        have hsq : (3 * Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) ^ 2 < ρ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt h1.le]
          have hs2 : s ^ 2 < ρ ^ 2 := by nlinarith
          have hs_eq : s ^ 2 = 9 / (1 + 9 * τ ^ 2) := by
            simp only [s, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + 9 * τ ^ 2)]
            norm_num
          rw [hs_eq, div_lt_iff₀ (by positivity)] at hs2
          linarith
        exact lt_of_pow_lt_pow_left₀ 2 hρ0.le hsq
      · simp only [φ]
        have hden : 1 + τ ^ 2 * (ρ / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) ^ 2 =
            (1 - τ ^ 2 * ρ ^ 2)⁻¹ := by
          rw [div_pow, Real.sq_sqrt h1.le]
          field_simp [h1.ne']
          ring
        rw [hden, Real.sqrt_inv, div_inv_eq_mul, div_mul_cancel₀ _ (Real.sqrt_pos.mpr h1).ne']
  rw [← hφ_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hφ_deriv hφ_inj]
  have hEq : Set.EqOn
      (fun r : ℝ => |φ' r| • (φ r ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * φ r ^ 2)))
      (fun r : ℝ => r ^ (-1 - v) * (1 + τ ^ 2 * r ^ 2) ^ ((v - 1) / 2)) (Set.Ioi 3) := by
    intro r hr
    have hr0 : 0 < r := by linarith [Set.mem_Ioi.mp hr]
    have hpos : 0 < 1 + τ ^ 2 * r ^ 2 := by positivity
    have hφ'_pos : 0 < φ' r := Real.rpow_pos_of_pos hpos _
    simp only [smul_eq_mul, abs_of_pos hφ'_pos, φ, φ']
    have h1 : 1 - τ ^ 2 * (r / Real.sqrt (1 + τ ^ 2 * r ^ 2)) ^ 2 = (1 + τ ^ 2 * r ^ 2)⁻¹ := by
      rw [div_pow, Real.sq_sqrt hpos.le]
      field_simp [hpos.ne']
      ring
    rw [h1, Real.sqrt_inv, div_inv_eq_mul,
      Real.div_rpow hr0.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hpos.le]
    have hdiv : r ^ (-1 - v) / (1 + τ ^ 2 * r ^ 2) ^ ((1 / 2 : ℝ) * (-1 - v)) =
        r ^ (-1 - v) * (1 + τ ^ 2 * r ^ 2) ^ (-((1 / 2 : ℝ) * (-1 - v))) := by
      rw [div_eq_mul_inv, Real.rpow_neg hpos.le]
    rw [hdiv]
    calc (1 + τ ^ 2 * r ^ 2) ^ (-(3 : ℝ) / 2) *
          (r ^ (-1 - v) * (1 + τ ^ 2 * r ^ 2) ^ (-((1 / 2 : ℝ) * (-1 - v))) *
            (1 + τ ^ 2 * r ^ 2) ^ (1 / 2 : ℝ))
        = r ^ (-1 - v) * ((1 + τ ^ 2 * r ^ 2) ^ (-(3 : ℝ) / 2) *
            (1 + τ ^ 2 * r ^ 2) ^ (-((1 / 2 : ℝ) * (-1 - v))) *
            (1 + τ ^ 2 * r ^ 2) ^ (1 / 2 : ℝ)) := by ring
      _ = r ^ (-1 - v) * (1 + τ ^ 2 * r ^ 2) ^ ((v - 1) / 2) := by
          rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
          congr 2; ring
  have hle : ∀ r ∈ Set.Ioi (3 : ℝ),
      r ^ (-1 - v) * (1 + τ ^ 2 * r ^ 2) ^ ((v - 1) / 2) ≤ r ^ (-1 - v) := by
    intro r hr
    have hr0 : 0 < r := by linarith [Set.mem_Ioi.mp hr]
    have hge1 : 1 ≤ 1 + τ ^ 2 * r ^ 2 := by nlinarith
    have hpow_le : (1 + τ ^ 2 * r ^ 2) ^ ((v - 1) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hge1 (by linarith)
    calc r ^ (-1 - v) * (1 + τ ^ 2 * r ^ 2) ^ ((v - 1) / 2)
        ≤ r ^ (-1 - v) * 1 := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = r ^ (-1 - v) := mul_one _
  apply MeasureTheory.setIntegral_mono_on
  · refine (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - v < -1) (by norm_num : (0 : ℝ) < 3)).mono'
      ?_ ?_
    · rw [aestronglyMeasurable_congr (ae_restrict_of_forall_mem measurableSet_Ioi hEq)]
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hrEq : |φ' r| • (φ r ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * φ r ^ 2)) =
          r ^ (-1 - v) * (1 + τ ^ 2 * r ^ 2) ^ ((v - 1) / 2) := hEq hr
      rw [hrEq]
      have hr0 : 0 < r := by linarith [Set.mem_Ioi.mp hr]
      rw [Real.norm_of_nonneg (by positivity)]
      exact hle r hr
  · exact integrableOn_Ioi_rpow_of_lt (by linarith : -1 - v < -1) (by norm_num : (0 : ℝ) < 3)
  · exact measurableSet_Ioi
  · intro r hr
    have hrEq : |φ' r| • (φ r ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * φ r ^ 2)) =
        r ^ (-1 - v) * (1 + τ ^ 2 * r ^ 2) ^ ((v - 1) / 2) := hEq hr
    rw [hrEq]
    exact hle r hr

private lemma curved_first_term_bound {τ x : ℝ} (hτ : 0 < τ) (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    let s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
    ∫ ρ in Set.Ioo s τ⁻¹, ρ ^ (x - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤
      (2 / x + 4) * τ ^ (-x) := by
  intro s
  have hs0 : 0 < s := by positivity
  have hs_lt : s < τ⁻¹ := by
    simp only [s]
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have hsq : (3 : ℝ) ^ 2 < (τ⁻¹ * Real.sqrt (1 + 9 * τ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have : τ⁻¹ ^ 2 * (1 + 9 * τ ^ 2) = τ⁻¹ ^ 2 + 9 := by field_simp [hτ.ne']
      rw [this]
      have : 0 < τ⁻¹ ^ 2 := by positivity
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hhalf_lt : (2 * τ)⁻¹ < τ⁻¹ := by
    rw [inv_lt_inv₀ (by positivity) hτ]; linarith
  have hint_rpow0 : IntegrableOn (fun ρ : ℝ => ρ ^ (x - 1)) (Set.Ioo 0 (2 * τ)⁻¹) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hmeas_int : Measurable (fun ρ : ℝ => ρ ^ (x - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by
    fun_prop
  have hint_full : IntegrableOn (fun ρ : ℝ => ρ ^ (x - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))
      (Set.Ioo 0 τ⁻¹) := by
    have hsplit : Set.Ioo (0 : ℝ) τ⁻¹ =
        Set.Ioo 0 (2 * τ)⁻¹ ∪ Set.Ico (2 * τ)⁻¹ τ⁻¹ := by
      ext ρ; constructor
      · rintro ⟨h1, h2⟩
        by_cases h : ρ < (2 * τ)⁻¹
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨not_lt.mp h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans hhalf_lt⟩
        · exact ⟨(inv_pos.mpr (by positivity : (0 : ℝ) < 2 * τ)).trans_le h1, h2⟩
    rw [hsplit]
    apply IntegrableOn.union
    · refine (hint_rpow0.const_mul 2).mono' hmeas_int.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
      have hρ0 : 0 < ρ := hρ.1
      have hτρ : τ * ρ ≤ 1 / 2 := by
        calc τ * ρ ≤ τ * (2 * τ)⁻¹ := mul_le_mul_of_nonneg_left hρ.2.le hτ.le
          _ = 1 / 2 := by field_simp [hτ.ne']
      have hsq : 1 / 2 ≤ Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
        rw [Real.le_sqrt (by norm_num) (by nlinarith [mul_nonneg hτ.le hρ0.le])]
        nlinarith [mul_nonneg hτ.le hρ0.le]
      rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
      calc ρ ^ (x - 1) * (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹
          ≤ ρ ^ (x - 1) * (1 / 2 : ℝ)⁻¹ := by gcongr
        _ = 2 * ρ ^ (x - 1) := by ring
    · rw [integrableOn_Ico_iff_integrableOn_Ioo]
      have hint_inv := (integrableOn_inv_sqrt_one_sub_sq hτ (by positivity) hhalf_lt).const_mul
        ((2 * τ)⁻¹ ^ (x - 1))
      refine hint_inv.mono' hmeas_int.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
      have hρ0 : 0 < ρ := (by positivity : (0 : ℝ) < (2 * τ)⁻¹).trans hρ.1
      have hρ_le : ρ ^ (x - 1) ≤ (2 * τ)⁻¹ ^ (x - 1) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hρ.1.le (by linarith)
      rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hρ_le (by positivity)
  have hsub : Set.Ioo s τ⁻¹ ⊆ Set.Ioo 0 τ⁻¹ := fun ρ hρ => ⟨hs0.trans hρ.1, hρ.2⟩
  have hle_full : ∫ ρ in Set.Ioo s τ⁻¹, ρ ^ (x - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤
      ∫ ρ in Set.Ioo 0 τ⁻¹, ρ ^ (x - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
    apply setIntegral_mono_set hint_full
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
      have hρ0 : 0 < ρ := hρ.1
      positivity
    · exact hsub.eventuallyLE
  have hsplit_int : ∫ ρ in Set.Ioo 0 τ⁻¹, ρ ^ (x - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) =
      (∫ ρ in Set.Ioo 0 (2 * τ)⁻¹, ρ ^ (x - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) +
      (∫ ρ in Set.Ioo (2 * τ)⁻¹ τ⁻¹, ρ ^ (x - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
      setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by positivity),
      ← intervalIntegral.integral_of_le (by positivity),
      ← intervalIntegral.integral_of_le hhalf_lt.le]
    symm
    apply intervalIntegral.integral_add_adjacent_intervals
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)]
      exact hint_full.mono_set (fun ρ hρ => ⟨hρ.1, hρ.2.trans hhalf_lt⟩)
    · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hhalf_lt.le]
      exact hint_full.mono_set (fun ρ hρ => ⟨(by positivity : (0 : ℝ) < (2 * τ)⁻¹).trans hρ.1, hρ.2⟩)
  have hpart1 : ∫ ρ in Set.Ioo 0 (2 * τ)⁻¹, ρ ^ (x - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤
      (2 / x) * τ ^ (-x) := by
    have hmono : ∫ ρ in Set.Ioo 0 (2 * τ)⁻¹, ρ ^ (x - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤
        ∫ ρ in Set.Ioo 0 (2 * τ)⁻¹, 2 * ρ ^ (x - 1) := by
      apply setIntegral_mono_on
      · exact hint_full.mono_set (fun ρ hρ => ⟨hρ.1, hρ.2.trans hhalf_lt⟩)
      · exact hint_rpow0.const_mul 2
      · exact measurableSet_Ioo
      · intro ρ hρ
        have hρ0 : 0 < ρ := hρ.1
        have hτρ : τ * ρ ≤ 1 / 2 := by
          calc τ * ρ ≤ τ * (2 * τ)⁻¹ := mul_le_mul_of_nonneg_left hρ.2.le hτ.le
            _ = 1 / 2 := by field_simp [hτ.ne']
        have hsq : 1 / 2 ≤ Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
          rw [Real.le_sqrt (by norm_num) (by nlinarith [mul_nonneg hτ.le hρ0.le])]
          nlinarith [mul_nonneg hτ.le hρ0.le]
        rw [div_eq_mul_inv]
        calc ρ ^ (x - 1) * (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹
            ≤ ρ ^ (x - 1) * (1 / 2 : ℝ)⁻¹ := by gcongr
          _ = 2 * ρ ^ (x - 1) := by ring
    have heval : ∫ ρ in Set.Ioo 0 (2 * τ)⁻¹, (2 : ℝ) * ρ ^ (x - 1) =
        2 * ((2 * τ)⁻¹ ^ x / x) := by
      rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by positivity),
        integral_rpow (Or.inl (by linarith))]
      have hx_eq : x - 1 + 1 = x := by ring
      rw [hx_eq, Real.zero_rpow hx0.ne', sub_zero]
    have hpow : (2 * τ)⁻¹ ^ x ≤ τ ^ (-x) := by
      rw [Real.rpow_neg hτ.le, ← Real.inv_rpow hτ.le]
      exact Real.rpow_le_rpow (by positivity) hhalf_lt.le hx0.le
    calc ∫ ρ in Set.Ioo 0 (2 * τ)⁻¹, ρ ^ (x - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
        ≤ 2 * ((2 * τ)⁻¹ ^ x / x) := hmono.trans_eq heval
      _ = (2 / x) * (2 * τ)⁻¹ ^ x := by ring
      _ ≤ (2 / x) * τ ^ (-x) := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hpart2 : ∫ ρ in Set.Ioo (2 * τ)⁻¹ τ⁻¹, ρ ^ (x - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤
      4 * τ ^ (-x) := by
    have hmono : ∫ ρ in Set.Ioo (2 * τ)⁻¹ τ⁻¹, ρ ^ (x - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤
        ∫ ρ in Set.Ioo (2 * τ)⁻¹ τ⁻¹, (2 * τ)⁻¹ ^ (x - 1) * (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹ := by
      apply setIntegral_mono_on
      · exact hint_full.mono_set (fun ρ hρ => ⟨(by positivity : (0 : ℝ) < (2 * τ)⁻¹).trans hρ.1, hρ.2⟩)
      · exact (integrableOn_inv_sqrt_one_sub_sq hτ (by positivity) hhalf_lt).const_mul _
      · exact measurableSet_Ioo
      · intro ρ hρ
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by positivity) hρ.1.le (by linarith)) (by positivity)
    rw [integral_const_mul, integral_inv_sqrt_one_sub_sq hτ (by positivity) hhalf_lt] at hmono
    have h1 : τ * (2 * τ)⁻¹ = 1 / 2 := by field_simp [hτ.ne']
    rw [h1] at hmono
    have hpi : Real.pi / 2 - Real.arcsin (1 / 2) ≤ 2 := by
      have h0 : 0 ≤ Real.arcsin (1 / 2) := Real.arcsin_nonneg.mpr (by norm_num)
      linarith [Real.pi_lt_four]
    have hpow2 : (2 * τ)⁻¹ ^ (x - 1) / τ ≤ 2 * τ ^ (-x) := by
      have h2τ : (2 * τ)⁻¹ = (2 : ℝ)⁻¹ * τ⁻¹ := by rw [mul_inv]
      rw [h2τ, Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow (by norm_num), Real.inv_rpow hτ.le,
        ← Real.rpow_neg (by norm_num), ← Real.rpow_neg hτ.le]
      have h2le : (2 : ℝ) ^ (-(x - 1)) ≤ 2 := by
        calc (2 : ℝ) ^ (-(x - 1)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
      have hτeq : τ ^ (-(x - 1)) / τ = τ ^ (-x) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one τ, ← Real.rpow_add hτ]
        congr 1; ring
      calc (2 : ℝ) ^ (-(x - 1)) * τ ^ (-(x - 1)) / τ
          = (2 : ℝ) ^ (-(x - 1)) * (τ ^ (-(x - 1)) / τ) := by ring
        _ = (2 : ℝ) ^ (-(x - 1)) * τ ^ (-x) := by rw [hτeq]
        _ ≤ 2 * τ ^ (-x) := mul_le_mul_of_nonneg_right h2le (by positivity)
    calc ∫ ρ in Set.Ioo (2 * τ)⁻¹ τ⁻¹, ρ ^ (x - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
        ≤ (2 * τ)⁻¹ ^ (x - 1) * ((Real.pi / 2 - Real.arcsin (1 / 2)) / τ) := hmono
      _ = (Real.pi / 2 - Real.arcsin (1 / 2)) * ((2 * τ)⁻¹ ^ (x - 1) / τ) := by ring
      _ ≤ 2 * (2 * τ ^ (-x)) := by
          apply mul_le_mul hpi hpow2 (by positivity) (by norm_num)
      _ = 4 * τ ^ (-x) := by ring
  linarith

private lemma norm_exp_I_mul_sub_one_le (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
  have hsq : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ^ 2 ≤ |t| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have htrig : (Real.cos t - 1) * (Real.cos t - 1) + Real.sin t * Real.sin t =
        (2 * Real.sin (t / 2)) ^ 2 := by
      have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
        have := Real.cos_two_mul (t / 2)
        have h2 : 2 * (t / 2) = t := by ring
        rw [h2] at this
        nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
      nlinarith [Real.sin_sq_add_cos_sq t]
    rw [htrig]
    have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
    have h1 : (2 * |Real.sin (t / 2)|) ^ 2 ≤ (2 * |t / 2|) ^ 2 := by nlinarith [abs_nonneg (Real.sin (t / 2))]
    have h2 : (2 * Real.sin (t / 2)) ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
    have h3 : (2 * |t / 2|) ^ 2 = |t| ^ 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) (abs_nonneg t) hsq

private lemma arcsin_le_pi_div_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.arcsin u ≤ (Real.pi / 2) * u := by
  have hθ0 : 0 ≤ Real.arcsin u := Real.arcsin_nonneg.mpr hu0
  have hθ1 : Real.arcsin u ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two u
  have hjordan : 2 / Real.pi * Real.arcsin u ≤ Real.sin (Real.arcsin u) :=
    Real.mul_le_sin hθ0 hθ1
  rw [Real.sin_arcsin (by linarith) hu1] at hjordan
  have hpi : 0 < Real.pi := Real.pi_pos
  have := mul_le_mul_of_nonneg_left hjordan (by positivity : (0 : ℝ) ≤ Real.pi / 2)
  have hcancel : Real.pi / 2 * (2 / Real.pi * Real.arcsin u) = Real.arcsin u := by
    field_simp [hpi.ne']
  linarith

private lemma integral_rpow_neg_div_sqrt_le {τ s v : ℝ} (hτ : 0 < τ) (hs0 : 0 < s)
    (hs_lt : s < τ⁻¹) (hv : 1 < v) :
    ∫ ρ in Set.Ioo s τ⁻¹, ρ ^ (-v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤
      s ^ (1 - v) / min (v - 1) 1 := by
  have hint_inv := integrableOn_inv_sqrt_one_sub_sq hτ hs0.le hs_lt
  have hmeas_rv : Measurable (fun ρ : ℝ => ρ ^ (-v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by
    fun_prop
  have hint_rv : IntegrableOn (fun ρ : ℝ => ρ ^ (-v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))
      (Set.Ioo s τ⁻¹) := by
    refine (hint_inv.const_mul (s ^ (-v))).mono' hmeas_rv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    have hρ0 : 0 < ρ := hs0.trans hρ.1
    rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hs0 hρ.1.le (by linarith)) (by positivity)
  have hm_pos : 0 < min (v - 1) 1 := lt_min (by linarith) zero_lt_one
  rw [le_div_iff₀ hm_pos, mul_comm]
  let G : ℝ → ℝ := fun ρ => -ρ ^ (1 - v) * Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
  let G' : ℝ → ℝ := fun ρ =>
    ((v - 1) * (1 - τ ^ 2 * ρ ^ 2) + τ ^ 2 * ρ ^ 2) *
      (ρ ^ (-v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))
  have hG_cont : ContinuousOn G (Set.Icc s τ⁻¹) := by
    have h1 : ContinuousOn (fun ρ : ℝ => -ρ ^ (1 - v)) (Set.Icc s τ⁻¹) :=
      (continuousOn_id.rpow_const (fun x hx => Or.inl (hs0.trans_le hx.1).ne')).neg
    exact h1.mul (by fun_prop)
  have hG_deriv : ∀ ρ ∈ Set.Ioo s τ⁻¹, HasDerivAt G (G' ρ) ρ := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hs0.trans hρ.1
    have hτρ_lt1 : τ * ρ < 1 := by
      calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
        _ = 1 := mul_inv_cancel₀ hτ.ne'
    have h1sub : 0 < 1 - τ ^ 2 * ρ ^ 2 := by nlinarith [mul_pos hτ hρ0]
    have hsq_pos : 0 < Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := Real.sqrt_pos.mpr h1sub
    have hd1 : HasDerivAt (fun x : ℝ => -x ^ (1 - v)) (-(1 - v) * ρ ^ (-v)) ρ := by
      have := (Real.hasDerivAt_rpow_const (p := 1 - v) (Or.inl hρ0.ne')).neg
      have hexp : 1 - v - 1 = -v := by ring
      rw [hexp] at this
      have heq : -((1 - v) * ρ ^ (-v)) = -(1 - v) * ρ ^ (-v) := by ring
      rwa [heq] at this
    have hd2 : HasDerivAt (fun x : ℝ => Real.sqrt (1 - τ ^ 2 * x ^ 2))
        (-(τ ^ 2 * ρ) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) ρ := by
      have ha : HasDerivAt (fun x : ℝ => 1 - τ ^ 2 * x ^ 2) (-(2 * τ ^ 2 * ρ)) ρ := by
        have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * ρ) ρ := by
          simpa using hasDerivAt_pow 2 ρ
        have := (hsq.const_mul (τ ^ 2)).const_sub 1
        have heq : -(τ ^ 2 * (2 * ρ)) = -(2 * τ ^ 2 * ρ) := by ring
        rwa [heq] at this
      have hs := ha.sqrt h1sub.ne'
      have heq : -(2 * τ ^ 2 * ρ) / (2 * Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) =
          -(τ ^ 2 * ρ) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by ring
      rwa [heq] at hs
    have hprod := hd1.mul hd2
    have hrpow_eq : ρ ^ (1 - v) * ρ = ρ ^ (-v) * ρ ^ 2 := by
      have h1 : ρ ^ (1 - v) * ρ = ρ ^ (2 - v) := by
        conv_lhs => arg 2; rw [← Real.rpow_one ρ]
        rw [← Real.rpow_add hρ0]; congr 1; ring
      have h2 : ρ ^ (-v) * ρ ^ 2 = ρ ^ (2 - v) := by
        rw [← Real.rpow_natCast ρ 2, ← Real.rpow_add hρ0]; congr 1; ring
      rw [h1, h2]
    have heq : -(1 - v) * ρ ^ (-v) * Real.sqrt (1 - τ ^ 2 * ρ ^ 2) +
        -ρ ^ (1 - v) * (-(τ ^ 2 * ρ) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) = G' ρ := by
      simp only [G']
      field_simp [hsq_pos.ne']
      rw [Real.sq_sqrt h1sub.le]
      linear_combination τ ^ 2 * hrpow_eq
    rwa [heq] at hprod
  have hmeas_G' : Measurable G' := by unfold G'; fun_prop
  have hG'_int : IntegrableOn G' (Set.Ioo s τ⁻¹) := by
    refine (hint_rv.const_mul (v + 1)).mono' hmeas_G'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    have hρ0 : 0 < ρ := hs0.trans hρ.1
    have hτρ_lt1 : τ * ρ < 1 := by
      calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
        _ = 1 := mul_inv_cancel₀ hτ.ne'
    have hτρ_sq_nonneg : 0 ≤ τ ^ 2 * ρ ^ 2 := by positivity
    have hτρ_sq_le1 : τ ^ 2 * ρ ^ 2 ≤ 1 := by nlinarith [mul_pos hτ hρ0]
    have h1sub : 0 < 1 - τ ^ 2 * ρ ^ 2 := by nlinarith [mul_pos hτ hρ0]
    simp only [G']
    rw [Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith
  have hG'_eval : ∫ ρ in Set.Ioo s τ⁻¹, G' ρ = G τ⁻¹ - G s := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hs_lt.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs_lt.le hG_cont hG_deriv
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs_lt.le).mpr hG'_int)
  have hG_diff : G τ⁻¹ - G s ≤ s ^ (1 - v) := by
    simp only [G]
    have hzero : 1 - τ ^ 2 * (τ⁻¹) ^ 2 = 0 := by field_simp [hτ.ne']; ring
    rw [hzero, Real.sqrt_zero, mul_zero, zero_sub, neg_mul, neg_neg]
    have hsq_le1 : Real.sqrt (1 - τ ^ 2 * s ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith
    calc s ^ (1 - v) * Real.sqrt (1 - τ ^ 2 * s ^ 2)
        ≤ s ^ (1 - v) * 1 := mul_le_mul_of_nonneg_left hsq_le1 (by positivity)
      _ = s ^ (1 - v) := mul_one _
  have hmono : min (v - 1) 1 * ∫ ρ in Set.Ioo s τ⁻¹, ρ ^ (-v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤
      ∫ ρ in Set.Ioo s τ⁻¹, G' ρ := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hint_rv.const_mul _) hG'_int measurableSet_Ioo
    intro ρ hρ
    have hρ0 : 0 < ρ := hs0.trans hρ.1
    have hτρ_lt1 : τ * ρ < 1 := by
      calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
        _ = 1 := mul_inv_cancel₀ hτ.ne'
    have h1sub : 0 < 1 - τ ^ 2 * ρ ^ 2 := by nlinarith [mul_pos hτ hρ0]
    simp only [G']
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hmin1 : min (v - 1) 1 ≤ v - 1 := min_le_left _ _
    have hmin2 : min (v - 1) 1 ≤ 1 := min_le_right _ _
    nlinarith [sq_nonneg (τ * ρ)]
  linarith

private lemma curvature_one_arm {τ v lam : ℝ} (hτ : 0 < τ) (hτ3 : 3 * τ ≤ 1 / 2)
    (hv : 1 < v) :
    let s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
    let K : ℝ := 1 + 1 / v + (1 + Real.pi * |lam| / 2) / min (v - 1) 1
    ‖(∫ ρ in Set.Ioo s τ⁻¹,
        Complex.exp (Complex.I * ((lam * Real.arcsin (τ * ρ) : ℝ) : ℂ)) *
          ((ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) : ℝ) : ℂ)) -
      ((∫ r in Set.Ioi (3 : ℝ), r ^ (-1 - v) : ℝ) : ℂ)‖ ≤
      τ * s ^ (1 - v) * K := by
  intro s K
  have hs0 : 0 < s := by positivity
  have hs_lt3 : s < 3 := by
    simp only [s]
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have h1 : 1 < Real.sqrt (1 + 9 * τ ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; nlinarith
    linarith
  have h3_lt : (3 : ℝ) < τ⁻¹ := by
    rw [← one_div, lt_div_iff₀ hτ]; linarith
  have hs_lt : s < τ⁻¹ := hs_lt3.trans h3_lt
  let f : ℝ → ℂ := fun ρ =>
    Complex.exp (Complex.I * ((lam * Real.arcsin (τ * ρ) : ℝ) : ℂ)) *
      ((ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) : ℝ) : ℂ)
  let g : ℝ → ℂ := fun ρ => ((ρ ^ (-1 - v) : ℝ) : ℂ)
  have hint_inv : IntegrableOn (fun ρ : ℝ => (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹) (Set.Ioo s τ⁻¹) :=
    integrableOn_inv_sqrt_one_sub_sq hτ hs0.le hs_lt
  have hmeas_f : Measurable f := by unfold f; fun_prop
  have hint_f : IntegrableOn f (Set.Ioo s τ⁻¹) := by
    refine (hint_inv.const_mul (s ^ (-1 - v))).mono' hmeas_f.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    have hρ0 : 0 < ρ := hs0.trans hρ.1
    simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_comm Complex.I (((lam * Real.arcsin (τ * ρ) : ℝ) : ℂ)),
      Complex.norm_exp_ofReal_mul_I, one_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))]
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hs0 hρ.1.le (by linarith)) (by positivity)
  have hint_g_Ioo : IntegrableOn g (Set.Ioo s τ⁻¹) := by
    have hmeas_r : Measurable (fun ρ : ℝ => ρ ^ (-1 - v)) := by fun_prop
    have hreal : IntegrableOn (fun ρ : ℝ => ρ ^ (-1 - v)) (Set.Ioo s τ⁻¹) := by
      refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := s ^ (-1 - v))).mono'
        hmeas_r.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
      have hρ0 : 0 < ρ := hs0.trans hρ.1
      rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos hs0 hρ.1.le (by linarith)
    exact Complex.ofRealCLM.integrable_comp hreal
  have hsplit_g : (∫ ρ in Set.Ioo s τ⁻¹, ρ ^ (-1 - v)) - (∫ r in Set.Ioi (3 : ℝ), r ^ (-1 - v)) =
      (∫ ρ in Set.Ioo s 3, ρ ^ (-1 - v)) - (∫ r in Set.Ioi τ⁻¹, r ^ (-1 - v)) := by
    have h1 : ∫ ρ in Set.Ioo s τ⁻¹, ρ ^ (-1 - v) =
        (∫ ρ in Set.Ioo s 3, ρ ^ (-1 - v)) + (∫ ρ in Set.Ioo 3 τ⁻¹, ρ ^ (-1 - v)) := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
        setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hs_lt.le,
        ← intervalIntegral.integral_of_le hs_lt3.le,
        ← intervalIntegral.integral_of_le h3_lt.le]
      symm
      apply intervalIntegral.integral_add_adjacent_intervals
      · refine (continuousOn_id.rpow_const fun x hx => Or.inl ?_).intervalIntegrable
        simp only [id_eq]
        rw [Set.uIcc_of_le hs_lt3.le] at hx
        linarith [hx.1]
      · refine (continuousOn_id.rpow_const fun x hx => Or.inl ?_).intervalIntegrable
        simp only [id_eq]
        rw [Set.uIcc_of_le h3_lt.le] at hx
        linarith [hx.1]
    have h2 : ∫ r in Set.Ioi (3 : ℝ), r ^ (-1 - v) =
        (∫ ρ in Set.Ioo 3 τ⁻¹, ρ ^ (-1 - v)) + (∫ r in Set.Ioi τ⁻¹, r ^ (-1 - v)) := by
      have hunion : Set.Ioi (3 : ℝ) = Set.Ioc 3 τ⁻¹ ∪ Set.Ioi τ⁻¹ :=
        (Set.Ioc_union_Ioi_eq_Ioi h3_lt.le).symm
      rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        ((integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num : (0 : ℝ) < 3)).mono_set
          (fun x hx => hx.1))
        (integrableOn_Ioi_rpow_of_lt (by linarith) (inv_pos.mpr hτ)),
        setIntegral_congr_set Ioo_ae_eq_Ioc]
    linarith
  have hdecomp : (∫ ρ in Set.Ioo s τ⁻¹, f ρ) - ((∫ r in Set.Ioi (3 : ℝ), r ^ (-1 - v) : ℝ) : ℂ) =
      (∫ ρ in Set.Ioo s τ⁻¹, (f ρ - g ρ)) +
      (((∫ ρ in Set.Ioo s 3, ρ ^ (-1 - v)) - (∫ r in Set.Ioi τ⁻¹, r ^ (-1 - v)) : ℝ) : ℂ) := by
    rw [integral_sub hint_f hint_g_Ioo]
    have hg_eq : ∫ ρ in Set.Ioo s τ⁻¹, g ρ = ((∫ ρ in Set.Ioo s τ⁻¹, ρ ^ (-1 - v) : ℝ) : ℂ) :=
      integral_ofReal
    rw [hg_eq, ← hsplit_g]
    push_cast
    ring
  rw [hdecomp]
  have htri : ‖(∫ ρ in Set.Ioo s τ⁻¹, (f ρ - g ρ)) +
      (((∫ ρ in Set.Ioo s 3, ρ ^ (-1 - v)) - (∫ r in Set.Ioi τ⁻¹, r ^ (-1 - v)) : ℝ) : ℂ)‖ ≤
      ‖∫ ρ in Set.Ioo s τ⁻¹, (f ρ - g ρ)‖ +
      |∫ ρ in Set.Ioo s 3, ρ ^ (-1 - v)| + |∫ r in Set.Ioi τ⁻¹, r ^ (-1 - v)| := by
    calc _ ≤ ‖∫ ρ in Set.Ioo s τ⁻¹, (f ρ - g ρ)‖ +
          ‖(((∫ ρ in Set.Ioo s 3, ρ ^ (-1 - v)) - (∫ r in Set.Ioi τ⁻¹, r ^ (-1 - v)) : ℝ) : ℂ)‖ :=
          norm_add_le _ _
      _ = ‖∫ ρ in Set.Ioo s τ⁻¹, (f ρ - g ρ)‖ +
          |(∫ ρ in Set.Ioo s 3, ρ ^ (-1 - v)) - (∫ r in Set.Ioi τ⁻¹, r ^ (-1 - v))| := by
          rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ _ := by linarith [abs_sub (∫ ρ in Set.Ioo s 3, ρ ^ (-1 - v)) (∫ r in Set.Ioi τ⁻¹, r ^ (-1 - v))]
  have hbound1 : ‖∫ ρ in Set.Ioo s τ⁻¹, (f ρ - g ρ)‖ ≤
      τ * s ^ (1 - v) * ((1 + Real.pi * |lam| / 2) / min (v - 1) 1) := by
    have hmeas_rv : Measurable (fun ρ : ℝ => ρ ^ (-v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by
      fun_prop
    have hint_rv : IntegrableOn (fun ρ : ℝ => ρ ^ (-v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))
        (Set.Ioo s τ⁻¹) := by
      refine (hint_inv.const_mul (s ^ (-v))).mono' hmeas_rv.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
      have hρ0 : 0 < ρ := hs0.trans hρ.1
      rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hs0 hρ.1.le (by linarith)) (by positivity)
    have hnorm_le : ‖∫ ρ in Set.Ioo s τ⁻¹, (f ρ - g ρ)‖ ≤
        ∫ ρ in Set.Ioo s τ⁻¹,
          (τ * (1 + Real.pi * |lam| / 2)) * (ρ ^ (-v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      apply setIntegral_mono_on
      · exact (hint_f.sub hint_g_Ioo).norm
      · exact hint_rv.const_mul _
      · exact measurableSet_Ioo
      · intro ρ hρ
        have hρ0 : 0 < ρ := hs0.trans hρ.1
        have hτρ_lt1 : τ * ρ < 1 := by
          calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
            _ = 1 := mul_inv_cancel₀ hτ.ne'
        have hτρ_pos : 0 < τ * ρ := mul_pos hτ hρ0
        have h1sub : 0 < 1 - τ ^ 2 * ρ ^ 2 := by nlinarith
        have hsq_pos : 0 < Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := Real.sqrt_pos.mpr h1sub
        have hfg : f ρ - g ρ =
            ((Complex.exp (Complex.I * ((lam * Real.arcsin (τ * ρ) : ℝ) : ℂ)) - 1) +
              ((1 - Real.sqrt (1 - τ ^ 2 * ρ ^ 2) : ℝ) : ℂ)) *
            ((ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) : ℝ) : ℂ) := by
          simp only [f, g]
          have hsq_ne : ((Real.sqrt (1 - τ ^ 2 * ρ ^ 2) : ℝ) : ℂ) ≠ 0 := by
            exact_mod_cast hsq_pos.ne'
          push_cast
          field_simp [hsq_ne]
          ring
        rw [hfg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))]
        have h1 : ‖Complex.exp (Complex.I * ((lam * Real.arcsin (τ * ρ) : ℝ) : ℂ)) - 1‖ ≤
            (Real.pi * |lam| / 2) * (τ * ρ) := by
          calc _ ≤ |lam * Real.arcsin (τ * ρ)| := norm_exp_I_mul_sub_one_le _
            _ = |lam| * Real.arcsin (τ * ρ) := by
                rw [abs_mul, abs_of_nonneg (Real.arcsin_nonneg.mpr hτρ_pos.le)]
            _ ≤ |lam| * ((Real.pi / 2) * (τ * ρ)) :=
                mul_le_mul_of_nonneg_left (arcsin_le_pi_div_two_mul hτρ_pos.le hτρ_lt1.le) (abs_nonneg _)
            _ = (Real.pi * |lam| / 2) * (τ * ρ) := by ring
        have h2 : ‖((1 - Real.sqrt (1 - τ ^ 2 * ρ ^ 2) : ℝ) : ℂ)‖ ≤ τ * ρ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          have hsq_le1 : Real.sqrt (1 - τ ^ 2 * ρ ^ 2) ≤ 1 := by
            rw [Real.sqrt_le_one]; nlinarith
          rw [abs_of_nonneg (by linarith)]
          have hmul : (1 - Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) * (1 + Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) =
              τ ^ 2 * ρ ^ 2 := by
            nlinarith [Real.sq_sqrt h1sub.le]
          nlinarith
        have hsum : ‖(Complex.exp (Complex.I * ((lam * Real.arcsin (τ * ρ) : ℝ) : ℂ)) - 1) +
            ((1 - Real.sqrt (1 - τ ^ 2 * ρ ^ 2) : ℝ) : ℂ)‖ ≤
            (1 + Real.pi * |lam| / 2) * (τ * ρ) := by
          calc _ ≤ _ + _ := norm_add_le _ _
            _ ≤ (Real.pi * |lam| / 2) * (τ * ρ) + τ * ρ := add_le_add h1 h2
            _ = (1 + Real.pi * |lam| / 2) * (τ * ρ) := by ring
        have hrpow_mul : ρ * ρ ^ (-1 - v) = ρ ^ (-v) := by
          conv_lhs => arg 1; rw [← Real.rpow_one ρ]
          rw [← Real.rpow_add hρ0]
          congr 1; ring
        calc _ ≤ ((1 + Real.pi * |lam| / 2) * (τ * ρ)) *
              (ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) :=
            mul_le_mul_of_nonneg_right hsum (by positivity)
          _ = (τ * (1 + Real.pi * |lam| / 2)) *
              ((ρ * ρ ^ (-1 - v)) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by ring
          _ = (τ * (1 + Real.pi * |lam| / 2)) * (ρ ^ (-v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by
            rw [hrpow_mul]
    rw [integral_const_mul] at hnorm_le
    calc ‖∫ ρ in Set.Ioo s τ⁻¹, (f ρ - g ρ)‖
        ≤ τ * (1 + Real.pi * |lam| / 2) *
            ∫ ρ in Set.Ioo s τ⁻¹, ρ ^ (-v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := hnorm_le
      _ ≤ τ * (1 + Real.pi * |lam| / 2) * (s ^ (1 - v) / min (v - 1) 1) :=
          mul_le_mul_of_nonneg_left (integral_rpow_neg_div_sqrt_le hτ hs0 hs_lt hv) (by positivity)
      _ = τ * s ^ (1 - v) * ((1 + Real.pi * |lam| / 2) / min (v - 1) 1) := by ring
  have hbound2 : |∫ ρ in Set.Ioo s 3, ρ ^ (-1 - v)| ≤ τ * s ^ (1 - v) := by
    have hnonneg : 0 ≤ ∫ ρ in Set.Ioo s 3, ρ ^ (-1 - v) :=
      setIntegral_nonneg measurableSet_Ioo (fun ρ hρ => by
        have hρ0 : 0 < ρ := hs0.trans hρ.1; positivity)
    rw [abs_of_nonneg hnonneg]
    have hmeas_r : Measurable (fun ρ : ℝ => ρ ^ (-1 - v)) := by fun_prop
    have hmono : ∫ ρ in Set.Ioo s 3, ρ ^ (-1 - v) ≤ ∫ _ in Set.Ioo s 3, s ^ (-1 - v) := by
      apply setIntegral_mono_on
      · refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := s ^ (-1 - v))).mono'
          hmeas_r.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
        have hρ0 : 0 < ρ := hs0.trans hρ.1
        rw [Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow_of_nonpos hs0 hρ.1.le (by linarith)
      · exact integrableOn_const (hs := measure_Ioo_lt_top.ne)
      · exact measurableSet_Ioo
      · intro ρ hρ
        exact Real.rpow_le_rpow_of_nonpos hs0 hρ.1.le (by linarith)
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)] at hmono
    have h3s : 3 - s ≤ τ * s ^ 2 := by
      have hsq : Real.sqrt (1 + 9 * τ ^ 2) - 1 ≤ (9 / 2) * τ ^ 2 := by
        have hge1 : 1 ≤ Real.sqrt (1 + 9 * τ ^ 2) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
        have hmul : (Real.sqrt (1 + 9 * τ ^ 2) - 1) * (Real.sqrt (1 + 9 * τ ^ 2) + 1) =
            9 * τ ^ 2 := by
          nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + 9 * τ ^ 2)]
        nlinarith
      have hsq_le2 : Real.sqrt (1 + 9 * τ ^ 2) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; nlinarith
      have hdiff : 3 - s = 3 * (Real.sqrt (1 + 9 * τ ^ 2) - 1) / Real.sqrt (1 + 9 * τ ^ 2) := by
        simp only [s]; field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + 9 * τ ^ 2)).ne']
      have hs2 : s ^ 2 = 9 / (1 + 9 * τ ^ 2) := by
        simp only [s, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + 9 * τ ^ 2)]; norm_num
      rw [hdiff, hs2]
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      have hrhs : τ * (9 / (1 + 9 * τ ^ 2)) * Real.sqrt (1 + 9 * τ ^ 2) =
          9 * τ / Real.sqrt (1 + 9 * τ ^ 2) := by
        have hpos : 0 < 1 + 9 * τ ^ 2 := by positivity
        field_simp [(Real.sqrt_pos.mpr hpos).ne', hpos.ne']
        rw [Real.sq_sqrt (by positivity)]
      rw [hrhs, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      nlinarith [Real.sqrt_nonneg (1 + 9 * τ ^ 2)]
    have hpow_eq : s ^ 2 * s ^ (-1 - v) = s ^ (1 - v) := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs0]
      congr 1; ring
    calc ∫ ρ in Set.Ioo s 3, ρ ^ (-1 - v)
        ≤ (3 - s) * s ^ (-1 - v) := hmono
      _ ≤ (τ * s ^ 2) * s ^ (-1 - v) := mul_le_mul_of_nonneg_right h3s (by positivity)
      _ = τ * (s ^ 2 * s ^ (-1 - v)) := by ring
      _ = τ * s ^ (1 - v) := by rw [hpow_eq]
  have hbound3 : |∫ r in Set.Ioi τ⁻¹, r ^ (-1 - v)| ≤ τ * s ^ (1 - v) * (1 / v) := by
    rw [integral_rpow_Ioi (inv_pos.mpr hτ) (by linarith)]
    rw [abs_of_nonneg (by positivity)]
    have h1 : (τ⁻¹) ^ (-v) = τ ^ v := by
      rw [Real.inv_rpow hτ.le, Real.rpow_neg hτ.le, inv_inv]
    rw [h1]
    have hτs : τ * s ≤ 1 := by
      have := mul_lt_mul_of_pos_left hs_lt hτ
      rw [mul_inv_cancel₀ hτ.ne'] at this
      exact this.le
    have hpow : τ ^ v ≤ τ * s ^ (1 - v) := by
      have hτv : τ ^ v = τ * τ ^ (v - 1) := by
        conv_lhs => rw [show v = 1 + (v - 1) by ring]
        rw [Real.rpow_add hτ, Real.rpow_one]
      rw [hτv]
      apply mul_le_mul_of_nonneg_left _ hτ.le
      rw [show (1 - v : ℝ) = -(v - 1) by ring, Real.rpow_neg hs0.le,
        ← Real.inv_rpow hs0.le]
      exact Real.rpow_le_rpow hτ.le (by rw [← one_div, le_div_iff₀ hs0]; linarith) (by linarith)
    calc τ ^ v / v ≤ (τ * s ^ (1 - v)) / v := div_le_div_of_nonneg_right hpow (by linarith)
      _ = τ * s ^ (1 - v) * (1 / v) := by ring
  calc _ ≤ _ := htri
    _ ≤ τ * s ^ (1 - v) * ((1 + Real.pi * |lam| / 2) / min (v - 1) 1) +
        τ * s ^ (1 - v) + τ * s ^ (1 - v) * (1 / v) := by linarith
    _ = τ * s ^ (1 - v) * K := by simp only [K]; ring

private lemma curvature_two_arms {τ v : ℝ} {m : ℤ} {z : ℂ} (hτ : 0 < τ) (hτ3 : 3 * τ ≤ 1 / 2)
    (hv : 1 < v) :
    let s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
    let K : ℝ := 1 + 1 / v + (1 + Real.pi * |(m : ℝ)| / 2) / min (v - 1) 1
    |(∫ ρ in Set.Ioo s τ⁻¹,
        ((z * Complex.exp (-Complex.I * ((m : ℝ) * Real.arcsin (τ * ρ) : ℝ))).re +
         (z * Complex.exp (-Complex.I * ((m : ℝ) * (Real.pi - Real.arcsin (τ * ρ)) : ℝ))).re) *
          (ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))) -
     (∫ r in Set.Ioi (3 : ℝ),
        ((z * Complex.exp (-Complex.I * ((m : ℝ) * 0 : ℝ))).re +
         (z * Complex.exp (-Complex.I * ((m : ℝ) * Real.pi : ℝ))).re) *
          r ^ (-1 - v))| ≤
      2 * ‖z‖ * τ * s ^ (1 - v) * K := by
  intro s K
  have hs0 : 0 < s := by positivity
  have h3_lt : (3 : ℝ) < τ⁻¹ := by rw [← one_div, lt_div_iff₀ hτ]; linarith
  have hs_lt3 : s < 3 := by
    simp only [s]
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have h1 : 1 < Real.sqrt (1 + 9 * τ ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; nlinarith
    linarith
  have hs_lt : s < τ⁻¹ := hs_lt3.trans h3_lt
  have hint_inv := integrableOn_inv_sqrt_one_sub_sq hτ hs0.le hs_lt
  have h_arm : ∀ (w : ℂ) (lam : ℝ),
      |(∫ ρ in Set.Ioo s τ⁻¹,
          (w * Complex.exp (Complex.I * ((lam * Real.arcsin (τ * ρ) : ℝ) : ℂ))).re *
            (ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))) -
       (∫ r in Set.Ioi (3 : ℝ), w.re * r ^ (-1 - v))| ≤
        ‖w‖ * τ * s ^ (1 - v) * (1 + 1 / v + (1 + Real.pi * |lam| / 2) / min (v - 1) 1) := by
    intro w lam
    have hI1 : ∫ ρ in Set.Ioo s τ⁻¹,
        (w * Complex.exp (Complex.I * ((lam * Real.arcsin (τ * ρ) : ℝ) : ℂ))).re *
          (ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) =
        (w * ∫ ρ in Set.Ioo s τ⁻¹,
          Complex.exp (Complex.I * ((lam * Real.arcsin (τ * ρ) : ℝ) : ℂ)) *
            ((ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) : ℝ) : ℂ)).re := by
      rw [← integral_const_mul]
      have hmeas_w : Measurable (fun ρ : ℝ =>
          w * (Complex.exp (Complex.I * ((lam * Real.arcsin (τ * ρ) : ℝ) : ℂ)) *
            ((ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) : ℝ) : ℂ))) := by fun_prop
      have hre : (∫ ρ in Set.Ioo s τ⁻¹,
          w * (Complex.exp (Complex.I * ((lam * Real.arcsin (τ * ρ) : ℝ) : ℂ)) *
            ((ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) : ℝ) : ℂ))).re =
          ∫ ρ in Set.Ioo s τ⁻¹,
            (w * (Complex.exp (Complex.I * ((lam * Real.arcsin (τ * ρ) : ℝ) : ℂ)) *
              ((ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) : ℝ) : ℂ))).re := by
        rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm]
        · rfl
        · refine (hint_inv.const_mul (‖w‖ * s ^ (-1 - v))).mono' hmeas_w.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
          have hρ0 : 0 < ρ := hs0.trans hρ.1
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            mul_comm Complex.I (((lam * Real.arcsin (τ * ρ) : ℝ) : ℂ)),
            Complex.norm_exp_ofReal_mul_I, one_mul,
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))]
          rw [div_eq_mul_inv, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hs0 hρ.1.le (by linarith))
              (by positivity)) (norm_nonneg w)
      rw [hre]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro ρ _
      dsimp only
      rw [← mul_assoc]
      simp [Complex.mul_re]
    have hI2 : ∫ r in Set.Ioi (3 : ℝ), w.re * r ^ (-1 - v) =
        (w * ((∫ r in Set.Ioi (3 : ℝ), r ^ (-1 - v) : ℝ) : ℂ)).re := by
      rw [integral_const_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hI1, hI2, ← Complex.sub_re, ← mul_sub]
    calc |(w * _).re| ≤ ‖w * _‖ := Complex.abs_re_le_norm _
      _ = ‖w‖ * ‖_‖ := norm_mul _ _
      _ ≤ ‖w‖ * (τ * s ^ (1 - v) * _) :=
          mul_le_mul_of_nonneg_left (curvature_one_arm hτ hτ3 hv) (norm_nonneg w)
      _ = _ := by ring
  have hint_c : ∀ lam' : ℝ, ∀ w : ℂ,
      IntegrableOn (fun ρ : ℝ =>
        (w * Complex.exp (Complex.I * ((lam' * Real.arcsin (τ * ρ) : ℝ) : ℂ))).re *
          (ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))) (Set.Ioo s τ⁻¹) := by
    intro lam' w
    have hmeas_c : Measurable (fun ρ : ℝ =>
        (w * Complex.exp (Complex.I * ((lam' * Real.arcsin (τ * ρ) : ℝ) : ℂ))).re *
          (ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))) := by fun_prop
    refine (hint_inv.const_mul (‖w‖ * s ^ (-1 - v))).mono' hmeas_c.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    have hρ0 : 0 < ρ := hs0.trans hρ.1
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))]
    have hre_le : |(w * Complex.exp (Complex.I * ((lam' * Real.arcsin (τ * ρ) : ℝ) : ℂ))).re| ≤ ‖w‖ := by
      calc _ ≤ ‖w * Complex.exp (Complex.I * ((lam' * Real.arcsin (τ * ρ) : ℝ) : ℂ))‖ :=
            Complex.abs_re_le_norm _
        _ = ‖w‖ := by
            rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [div_eq_mul_inv, mul_assoc]
    exact mul_le_mul hre_le
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hs0 hρ.1.le (by linarith))
        (by positivity)) (by positivity) (norm_nonneg w)
  let w2 : ℂ := z * Complex.exp (-Complex.I * (((m : ℝ) * Real.pi : ℝ) : ℂ))
  have hw2_norm : ‖w2‖ = ‖z‖ := by
    simp only [w2, norm_mul]
    have h1 : -Complex.I * (((m : ℝ) * Real.pi : ℝ) : ℂ) = (((-((m : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hEq1 : ∀ ρ : ℝ,
      (z * Complex.exp (-Complex.I * ((m : ℝ) * Real.arcsin (τ * ρ) : ℝ))).re *
          (ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) =
      (z * Complex.exp (Complex.I * (((-(m : ℝ)) * Real.arcsin (τ * ρ) : ℝ) : ℂ))).re *
          (ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by
    intro ρ; congr 3; push_cast; ring
  have hEq2 : ∀ ρ : ℝ,
      (z * Complex.exp (-Complex.I * ((m : ℝ) * (Real.pi - Real.arcsin (τ * ρ)) : ℝ))).re *
          (ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) =
      (w2 * Complex.exp (Complex.I * (((m : ℝ) * Real.arcsin (τ * ρ) : ℝ) : ℂ))).re *
          (ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by
    intro ρ
    simp only [w2, mul_assoc, ← Complex.exp_add]
    congr 4; push_cast; ring
  have hC : (∫ ρ in Set.Ioo s τ⁻¹,
      ((z * Complex.exp (-Complex.I * ((m : ℝ) * Real.arcsin (τ * ρ) : ℝ))).re +
       (z * Complex.exp (-Complex.I * ((m : ℝ) * (Real.pi - Real.arcsin (τ * ρ)) : ℝ))).re) *
        (ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))) =
      (∫ ρ in Set.Ioo s τ⁻¹,
        (z * Complex.exp (Complex.I * (((-(m : ℝ)) * Real.arcsin (τ * ρ) : ℝ) : ℂ))).re *
          (ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))) +
      (∫ ρ in Set.Ioo s τ⁻¹,
        (w2 * Complex.exp (Complex.I * (((m : ℝ) * Real.arcsin (τ * ρ) : ℝ) : ℂ))).re *
          (ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))) := by
    rw [← integral_add (hint_c (-(m : ℝ)) z) (hint_c (m : ℝ) w2)]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro ρ _
    dsimp only
    rw [add_mul, hEq1 ρ, hEq2 ρ]
  have hS : (∫ r in Set.Ioi (3 : ℝ),
      ((z * Complex.exp (-Complex.I * ((m : ℝ) * 0 : ℝ))).re +
       (z * Complex.exp (-Complex.I * ((m : ℝ) * Real.pi : ℝ))).re) *
        r ^ (-1 - v)) =
      (∫ r in Set.Ioi (3 : ℝ), z.re * r ^ (-1 - v)) +
      (∫ r in Set.Ioi (3 : ℝ), w2.re * r ^ (-1 - v)) := by
    have hint_r := integrableOn_Ioi_rpow_of_lt (by linarith : -1 - v < -1) (by norm_num : (0 : ℝ) < 3)
    rw [← integral_add (hint_r.const_mul _) (hint_r.const_mul _)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r _
    dsimp only
    simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, w2]
    ring
  rw [hC, hS]
  have h1 := h_arm z (-(m : ℝ))
  have h2 := h_arm w2 (m : ℝ)
  rw [abs_neg] at h1
  rw [hw2_norm] at h2
  have hsub_eq :
      ((∫ ρ in Set.Ioo s τ⁻¹,
        (z * Complex.exp (Complex.I * (((-(m : ℝ)) * Real.arcsin (τ * ρ) : ℝ) : ℂ))).re *
          (ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))) +
       (∫ ρ in Set.Ioo s τ⁻¹,
        (w2 * Complex.exp (Complex.I * (((m : ℝ) * Real.arcsin (τ * ρ) : ℝ) : ℂ))).re *
          (ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)))) -
      ((∫ r in Set.Ioi (3 : ℝ), z.re * r ^ (-1 - v)) +
       (∫ r in Set.Ioi (3 : ℝ), w2.re * r ^ (-1 - v))) =
      ((∫ ρ in Set.Ioo s τ⁻¹,
        (z * Complex.exp (Complex.I * (((-(m : ℝ)) * Real.arcsin (τ * ρ) : ℝ) : ℂ))).re *
          (ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))) -
       (∫ r in Set.Ioi (3 : ℝ), z.re * r ^ (-1 - v))) +
      ((∫ ρ in Set.Ioo s τ⁻¹,
        (w2 * Complex.exp (Complex.I * (((m : ℝ) * Real.arcsin (τ * ρ) : ℝ) : ℂ))).re *
          (ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))) -
       (∫ r in Set.Ioi (3 : ℝ), w2.re * r ^ (-1 - v))) := by ring
  rw [hsub_eq]
  calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
    _ ≤ _ + _ := add_le_add h1 h2
    _ = 2 * ‖z‖ * τ * s ^ (1 - v) * K := by simp only [K]; ring

-- Section 2: Discrete Parseval and fibre expansion

private def aCoeff (h : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | j + 2 => h (j + 2)

private noncomputable def cTerm (n : ℕ) (h : ℕ → ℂ) (ρ θ : ℝ) (m : ℕ) : ℂ :=
  aCoeff h m * ((ρ ^ (-((m : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
    Complex.exp (-Complex.I * (((m : ℝ) * θ / (n : ℝ) : ℝ) : ℂ))

private noncomputable def fibrePart (n : ℕ) (h : ℕ → ℂ) (r : Fin n) (ρ θ : ℝ) : ℂ :=
  ∑' q : ℕ, cTerm n h ρ θ (q * n + r.val)

private lemma norm_h_le_sqrt_energy {n : ℕ} {h : ℕ → ℂ}
    (hsumm : Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2))
    (henergy : (∑' j : ℕ, ‖h (j + 2)‖ ^ 2) ≤ (n : ℝ) / Real.pi) (j : ℕ) :
    ‖h (j + 2)‖ ≤ Real.sqrt ((n : ℝ) / Real.pi) := by
  have h1 : ‖h (j + 2)‖ ^ 2 ≤ ∑' k : ℕ, ‖h (k + 2)‖ ^ 2 :=
    hsumm.le_tsum j (fun k _ => sq_nonneg _)
  exact Real.le_sqrt_of_sq_le (h1.trans henergy)

private lemma norm_aCoeff_le {n : ℕ} (hn : 10 ≤ n) {h : ℕ → ℂ}
    (hsumm : Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2))
    (henergy : (∑' j : ℕ, ‖h (j + 2)‖ ^ 2) ≤ (n : ℝ) / Real.pi) (m : ℕ) :
    ‖aCoeff h m‖ ≤ Real.sqrt ((n : ℝ) / Real.pi) := by
  match m with
  | 0 =>
    simp only [aCoeff, norm_one]
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn
    rw [one_le_div Real.pi_pos]
    linarith [Real.pi_lt_four]
  | 1 =>
    simp only [aCoeff, norm_zero]
    positivity
  | j + 2 =>
    exact norm_h_le_sqrt_energy hsumm henergy j

private lemma norm_cTerm_le {n : ℕ} (hn : 10 ≤ n) {h : ℕ → ℂ}
    (hsumm : Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2))
    (henergy : (∑' j : ℕ, ‖h (j + 2)‖ ^ 2) ≤ (n : ℝ) / Real.pi)
    {ρ : ℝ} (hρ : 1 < ρ) (θ : ℝ) (m : ℕ) :
    ‖cTerm n h ρ θ m‖ ≤ Real.sqrt ((n : ℝ) / Real.pi) * (ρ ^ (-(1 / (n : ℝ)))) ^ m := by
  simp only [cTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hexp : ‖Complex.exp (-Complex.I * (((m : ℝ) * θ / (n : ℝ) : ℝ) : ℂ))‖ = 1 := by
    have h1 : -Complex.I * (((m : ℝ) * θ / (n : ℝ) : ℝ) : ℂ) =
        (((-((m : ℝ) * θ / (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [h1, Complex.norm_exp_ofReal_mul_I]
  rw [hexp, mul_one, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ρ ^ (-((m : ℝ) / (n : ℝ))))]
  have hrpow : ρ ^ (-((m : ℝ) / (n : ℝ))) = (ρ ^ (-(1 / (n : ℝ)))) ^ m := by
    rw [← Real.rpow_natCast (ρ ^ (-(1 / (n : ℝ)))) m, ← Real.rpow_mul (by linarith)]
    congr 1; ring
  rw [hrpow]
  exact mul_le_mul_of_nonneg_right (norm_aCoeff_le hn hsumm henergy m) (by positivity)

private lemma summable_norm_cTerm {n : ℕ} (hn : 10 ≤ n) {h : ℕ → ℂ}
    (hsumm : Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2))
    (henergy : (∑' j : ℕ, ‖h (j + 2)‖ ^ 2) ≤ (n : ℝ) / Real.pi)
    {ρ : ℝ} (hρ : 1 < ρ) (θ : ℝ) :
    Summable (fun m : ℕ => ‖cTerm n h ρ θ m‖) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlt1 : ρ ^ (-(1 / (n : ℝ))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hρ (neg_lt_zero.mpr (by positivity))
  have hgeom : Summable (fun m : ℕ => Real.sqrt ((n : ℝ) / Real.pi) * (ρ ^ (-(1 / (n : ℝ)))) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) hlt1).mul_left _
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_cTerm_le hn hsumm henergy hρ θ) hgeom

private lemma discrete_parseval {n : ℕ} (hn : 0 < n) (v : Fin n → ℂ) :
    ∑ ν : Fin n,
      ‖∑ r : Fin n, v r *
        Complex.exp (-Complex.I * (((2 * Real.pi * (r.val : ℝ) * (ν.val : ℝ) / (n : ℝ) : ℝ) : ℂ)))‖ ^ 2 =
      (n : ℝ) * ∑ r : Fin n, ‖v r‖ ^ 2 := by
  let ω : Fin n → Fin n → ℂ := fun r ν =>
    Complex.exp (-Complex.I * (((2 * Real.pi * (r.val : ℝ) * (ν.val : ℝ) / (n : ℝ) : ℝ) : ℂ)))
  have hortho : ∀ r r' : Fin n,
      ∑ ν : Fin n, ω r ν * starRingEnd ℂ (ω r' ν) = if r = r' then (n : ℂ) else 0 := by
    intro r r'
    let ζ : ℂ := Complex.exp (-Complex.I *
      (((2 * Real.pi * ((r.val : ℝ) - (r'.val : ℝ)) / (n : ℝ) : ℝ) : ℂ)))
    have hterm : ∀ ν : Fin n, ω r ν * starRingEnd ℂ (ω r' ν) = ζ ^ ν.val := by
      intro ν
      simp only [ω, ζ, ← Complex.exp_conj, ← Complex.exp_nat_mul]
      rw [← Complex.exp_add]
      congr 1
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
      push_cast
      ring
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k)]
    by_cases hrr' : r = r'
    · subst hrr'
      have hζ1 : ζ = 1 := by simp [ζ]
      simp [hζ1]
    · simp only [if_neg hrr']
      have hζne : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨k, hk⟩ := h1
        have hre : -(2 * Real.pi * ((r.val : ℝ) - (r'.val : ℝ)) / (n : ℝ)) =
            (k : ℝ) * (2 * Real.pi) := by
          have := congr_arg Complex.im hk
          simp [Complex.mul_im, Complex.mul_re] at this
          linarith
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        have hdiv : ((r.val : ℝ) - (r'.val : ℝ)) = -((k : ℝ) * (n : ℝ)) := by
          have h1 : (2 * Real.pi) * (-(((r.val : ℝ) - (r'.val : ℝ)) / (n : ℝ))) =
              (2 * Real.pi) * (k : ℝ) := by
            calc (2 * Real.pi) * (-(((r.val : ℝ) - (r'.val : ℝ)) / (n : ℝ)))
                = -(2 * Real.pi * ((r.val : ℝ) - (r'.val : ℝ)) / (n : ℝ)) := by ring
              _ = (k : ℝ) * (2 * Real.pi) := hre
              _ = (2 * Real.pi) * (k : ℝ) := by ring
          have h2 : -(((r.val : ℝ) - (r'.val : ℝ)) / (n : ℝ)) = (k : ℝ) :=
            mul_left_cancel₀ hpi h1
          field_simp [hn0] at h2 ⊢
          linarith
        have hint : (r.val : ℤ) - (r'.val : ℤ) = -(k * (n : ℤ)) := by
          exact_mod_cast hdiv
        have hlt : |(r.val : ℤ) - (r'.val : ℤ)| < (n : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        rw [hint, abs_neg, abs_mul, abs_of_pos (by exact_mod_cast hn : (0 : ℤ) < n)] at hlt
        have hk0 : |k| = 0 := by nlinarith [abs_nonneg k]
        have hk0' : k = 0 := abs_eq_zero.mp hk0
        rw [hk0'] at hint
        apply hrr'
        exact Fin.ext (by omega)
      rw [geom_sum_eq hζne]
      have hζn : ζ ^ n = 1 := by
        simp only [ζ, ← Complex.exp_nat_mul]
        have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
        have hexp : (n : ℂ) * (-Complex.I *
            (((2 * Real.pi * ((r.val : ℝ) - (r'.val : ℝ)) / (n : ℝ) : ℝ) : ℂ))) =
            (((r'.val : ℤ) - (r.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          field_simp [hn0]
          ring
        rw [hexp]
        exact Complex.exp_int_mul_two_pi_mul_I _
      rw [hζn, sub_self, zero_div]
  apply Complex.ofReal_injective
  push_cast
  have hnorm_sq : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  simp_rw [hnorm_sq]
  have hω : ∀ r ν : Fin n,
      Complex.exp (-Complex.I * (2 * (Real.pi : ℂ) * ((r.val : ℕ) : ℂ) * ((ν.val : ℕ) : ℂ) / (n : ℂ))) =
        ω r ν := fun r ν => by simp only [ω]; push_cast; rfl
  simp_rw [hω]
  calc ∑ ν : Fin n, (∑ r : Fin n, v r * ω r ν) * starRingEnd ℂ (∑ r' : Fin n, v r' * ω r' ν)
      = ∑ ν : Fin n, ∑ r : Fin n, ∑ r' : Fin n,
          (v r * starRingEnd ℂ (v r')) * (ω r ν * starRingEnd ℂ (ω r' ν)) := by
        congr 1; ext ν
        rw [map_sum, Finset.sum_mul]
        congr 1; ext r
        rw [Finset.mul_sum]
        congr 1; ext r'
        rw [map_mul]; ring
    _ = ∑ r : Fin n, ∑ r' : Fin n,
          (v r * starRingEnd ℂ (v r')) * ∑ ν : Fin n, ω r ν * starRingEnd ℂ (ω r' ν) := by
        rw [Finset.sum_comm]
        congr 1; ext r
        rw [Finset.sum_comm]
        congr 1; ext r'
        rw [Finset.mul_sum]
    _ = ∑ r : Fin n, ∑ r' : Fin n,
          (v r * starRingEnd ℂ (v r')) * (if r = r' then (n : ℂ) else 0) := by
        congr 1; ext r; congr 1; ext r'; rw [hortho r r']
    _ = ∑ r : Fin n, (v r * starRingEnd ℂ (v r)) * (n : ℂ) := by
        congr 1; ext r
        simp
    _ = (n : ℂ) * ∑ r : Fin n, v r * starRingEnd ℂ (v r) := by
        rw [Finset.mul_sum]
        congr 1; ext r; ring

private lemma fibre_parseval {n : ℕ} (hn : 10 ≤ n) {h : ℕ → ℂ}
    (hsumm : Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2))
    (henergy : (∑' j : ℕ, ‖h (j + 2)‖ ^ 2) ≤ (n : ℝ) / Real.pi)
    {ρ : ℝ} (hρ : 1 < ρ) (θ : ℝ) :
    (1 / (n : ℝ)) *
      ∑ ν : Fin n,
        ‖(1 : ℂ) + ∑' j : ℕ,
          h (j + 2) *
            ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
            Complex.exp (-Complex.I *
              ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
                (n : ℝ) : ℝ) : ℂ))‖ ^ 2 =
      ∑ r : Fin n, ‖fibrePart n h r ρ θ‖ ^ 2 := by
  have hn_pos : 0 < n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  let ω : Fin n → Fin n → ℂ := fun r ν =>
    Complex.exp (-Complex.I * (((2 * Real.pi * (r.val : ℝ) * (ν.val : ℝ) / (n : ℝ) : ℝ) : ℂ)))
  have hinner : ∀ ν : Fin n,
      (1 : ℂ) + ∑' j : ℕ,
        h (j + 2) *
          ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
          Complex.exp (-Complex.I *
            ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
              (n : ℝ) : ℝ) : ℂ)) =
      ∑ r : Fin n, fibrePart n h r ρ θ * ω r ν := by
    intro ν
    let g : ℕ → ℂ := fun m =>
      cTerm n h ρ θ m *
        Complex.exp (-Complex.I * (((2 * Real.pi * (m : ℝ) * (ν.val : ℝ) / (n : ℝ) : ℝ) : ℂ)))
    have hg_summ_norm : Summable (fun m : ℕ => ‖g m‖) := by
      have hEq : ∀ m : ℕ, ‖g m‖ = ‖cTerm n h ρ θ m‖ := by
        intro m
        simp only [g, norm_mul]
        have h1 : -Complex.I * (((2 * Real.pi * (m : ℝ) * (ν.val : ℝ) / (n : ℝ) : ℝ) : ℂ)) =
            (((-(2 * Real.pi * (m : ℝ) * (ν.val : ℝ) / (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [h1, Complex.norm_exp_ofReal_mul_I, mul_one]
      simp_rw [hEq]
      exact summable_norm_cTerm hn hsumm henergy hρ θ
    have hg_summ : Summable g := hg_summ_norm.of_norm
    have hpeel : (1 : ℂ) + ∑' j : ℕ,
        h (j + 2) *
          ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
          Complex.exp (-Complex.I *
            ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
              (n : ℝ) : ℝ) : ℂ)) = ∑' m : ℕ, g m := by
      have hg_summ1 : Summable (fun b : ℕ => g (b + 1)) := hg_summ.comp_injective Nat.succ_injective
      rw [hg_summ.tsum_eq_zero_add, hg_summ1.tsum_eq_zero_add]
      have hg0 : g 0 = 1 := by simp [g, cTerm, aCoeff]
      have hg1 : g 1 = 0 := by simp [g, cTerm, aCoeff]
      rw [hg0, hg1, zero_add]
      congr 1
      apply tsum_congr
      intro j
      simp only [g, cTerm, aCoeff, mul_assoc, ← Complex.exp_add]
      congr 3; push_cast; ring
    rw [hpeel]
    let e : Fin n × ℕ ≃ ℕ :=
      { toFun := fun rq => rq.2 * n + rq.1.val
        invFun := fun m => (⟨m % n, Nat.mod_lt m hn_pos⟩, m / n)
        left_inv := fun ⟨r, q⟩ => by
          ext
          · dsimp only
            rw [Nat.mul_add_mod_of_lt r.isLt]
          · dsimp only
            rw [mul_comm q n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt r.isLt, add_zero]
        right_inv := fun m => by
          dsimp only
          rw [mul_comm, Nat.div_add_mod] }
    rw [← e.tsum_eq g]
    have hg_e : ∀ rq : Fin n × ℕ, g (e rq) = cTerm n h ρ θ (rq.2 * n + rq.1.val) * ω rq.1 ν := by
      rintro ⟨r, q⟩
      simp only [g, e, Equiv.coe_fn_mk, ω]
      congr 1
      have hper : Complex.exp (-Complex.I * (((2 * Real.pi * ((q * n + r.val : ℕ) : ℝ) * (ν.val : ℝ) / (n : ℝ) : ℝ) : ℂ))) =
          Complex.exp (-Complex.I * (((2 * Real.pi * (r.val : ℝ) * (ν.val : ℝ) / (n : ℝ) : ℝ) : ℂ))) *
          Complex.exp (((-((q * ν.val : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
        rw [← Complex.exp_add]
        congr 1
        have hn_neC : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
        push_cast
        field_simp [hn_neC]
        ring
      rw [hper, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp_rw [hg_e]
    have hprod_summ : Summable (fun rq : Fin n × ℕ => cTerm n h ρ θ (rq.2 * n + rq.1.val) * ω rq.1 ν) := by
      simp_rw [← hg_e]
      exact hg_summ.comp_injective e.injective
    rw [Summable.tsum_prod' hprod_summ (fun r => hprod_summ.comp_injective (Prod.mk_right_injective r)),
      tsum_fintype]
    congr 1; ext r
    dsimp only
    rw [tsum_mul_right]
    rfl
  simp_rw [hinner]
  rw [discrete_parseval hn_pos (fun r => fibrePart n h r ρ θ)]
  field_simp [hn_ne]

-- Section 3: Termwise integration, row-sum bounds, and assembly of H3

private lemma integral_tsum_of_bound {ι : Type*} [Countable ι] {μ : Measure ℝ}
    {f : ι → ℝ → ℝ} {c : ι → ℝ} {g : ℝ → ℝ}
    (hf_meas : ∀ i, Measurable (f i))
    (_hc_nonneg : ∀ i, 0 ≤ c i) (hc_summ : Summable c)
    (hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hg_int : Integrable g μ)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ c i * g x) :
    Integrable (fun x => ∑' i, f i x) μ ∧
      Summable (fun i => ∫ x, f i x ∂μ) ∧
      ∫ x, (∑' i, f i x) ∂μ = ∑' i, ∫ x, f i x ∂μ := by
  have hf_int : ∀ i, Integrable (f i) μ := fun i =>
    (hg_int.const_mul (c i)).mono' (hf_meas i).aestronglyMeasurable (hbound i)
  have hnorm_le : ∀ i, ∫ x, ‖f i x‖ ∂μ ≤ c i * ∫ x, g x ∂μ := fun i => by
    calc ∫ x, ‖f i x‖ ∂μ ≤ ∫ x, c i * g x ∂μ :=
          integral_mono_ae (hf_int i).norm (hg_int.const_mul (c i)) (hbound i)
      _ = c i * ∫ x, g x ∂μ := integral_const_mul _ _
  have hsum_norm : Summable (fun i => ∫ x, ‖f i x‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _)) hnorm_le
      (hc_summ.mul_right _)
  have hhas := hasSum_integral_of_summable_integral_norm hf_int hsum_norm
  have hall : ∀ᵐ x ∂μ, ∀ i, ‖f i x‖ ≤ c i * g x := ae_all_iff.mpr hbound
  have hmeas_sum : AEStronglyMeasurable (fun x => ∑' i, f i x) μ := by
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset ι))
      (fun s => Finset.aestronglyMeasurable_sum s (fun i _ => (hf_meas i).aestronglyMeasurable)) ?_
    filter_upwards [hall, hg_nonneg] with x hx hgx
    have hxsumm : Summable (fun i => f i x) :=
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hx (hc_summ.mul_right (g x))).of_norm
    have hEq : (fun s : Finset ι => (∑ i ∈ s, f i) x) = (fun s : Finset ι => ∑ i ∈ s, f i x) := by
      ext s; exact Finset.sum_apply x s f
    rw [hEq]
    exact hxsumm.hasSum
  have hint_sum : Integrable (fun x => ∑' i, f i x) μ := by
    refine (hg_int.const_mul (∑' i, c i)).mono' hmeas_sum ?_
    filter_upwards [hall, hg_nonneg] with x hx hgx
    have hxsumm_norm : Summable (fun i => ‖f i x‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hx (hc_summ.mul_right (g x))
    calc ‖∑' i, f i x‖ ≤ ∑' i, ‖f i x‖ := norm_tsum_le_tsum_norm hxsumm_norm
      _ ≤ ∑' i, c i * g x := hxsumm_norm.tsum_le_tsum hx (hc_summ.mul_right (g x))
      _ = (∑' i, c i) * g x := tsum_mul_right
  exact ⟨hint_sum, hhas.summable, hhas.tsum_eq.symm⟩

private lemma tsum_linear_two_fifths :
    Summable (fun l : ℕ => ((l : ℝ) + 2) * (2 / 5 : ℝ) ^ (l + 1)) ∧
      ∑' l : ℕ, ((l : ℝ) + 2) * (2 / 5 : ℝ) ^ (l + 1) = 16 / 9 := by
  have hr_norm : ‖(2 / 5 : ℝ)‖ < 1 := by norm_num
  have h1 : Summable (fun l : ℕ => (l : ℝ) * (2 / 5 : ℝ) ^ l) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hr_norm).summable
  have h2 : Summable (fun l : ℕ => 2 * (2 / 5 : ℝ) ^ l) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
  have hEq : ∀ l : ℕ, ((l : ℝ) + 2) * (2 / 5 : ℝ) ^ (l + 1) =
      (2 / 5 : ℝ) * ((l : ℝ) * (2 / 5 : ℝ) ^ l + 2 * (2 / 5 : ℝ) ^ l) := by
    intro l; rw [pow_succ]; ring
  simp_rw [hEq]
  refine ⟨(h1.add h2).mul_left (2 / 5), ?_⟩
  rw [tsum_mul_left, h1.tsum_add h2, tsum_coe_mul_geometric_of_norm_lt_one hr_norm,
    tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma row_sum_two_fifths (q : ℕ) :
    Summable (fun p : ℕ => (1 + |(q : ℝ) - (p : ℝ)|) * (2 / 5 : ℝ) ^ Int.natAbs ((q : ℤ) - (p : ℤ))) ∧
      ∑' p : ℕ, (1 + |(q : ℝ) - (p : ℝ)|) * (2 / 5 : ℝ) ^ Int.natAbs ((q : ℤ) - (p : ℤ)) ≤ 5 := by
  let f : ℕ → ℝ := fun p =>
    (1 + |(q : ℝ) - (p : ℝ)|) * (2 / 5 : ℝ) ^ Int.natAbs ((q : ℤ) - (p : ℤ))
  have hf_shift : ∀ l : ℕ, f (q + 1 + l) = ((l : ℝ) + 2) * (2 / 5 : ℝ) ^ (l + 1) := by
    intro l
    simp only [f]
    have h1 : |(q : ℝ) - ((q + 1 + l : ℕ) : ℝ)| = (l : ℝ) + 1 := by
      push_cast
      rw [show (q : ℝ) - ((q : ℝ) + 1 + (l : ℝ)) = -((l : ℝ) + 1) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
    have h2 : Int.natAbs ((q : ℤ) - ((q + 1 + l : ℕ) : ℤ)) = l + 1 := by omega
    rw [h1, h2]; ring
  have htail_summ : Summable (fun l : ℕ => f (q + 1 + l)) := by
    simp_rw [hf_shift]
    exact tsum_linear_two_fifths.1
  have hf_summ : Summable f := (summable_nat_add_iff (q + 1)).mp (by
    simpa only [add_comm _ (q + 1)] using htail_summ)
  refine ⟨hf_summ, ?_⟩
  rw [← hf_summ.sum_add_tsum_nat_add (q + 1)]
  have htail_eq : ∑' l : ℕ, f (l + (q + 1)) = 16 / 9 := by
    have : (fun l : ℕ => f (l + (q + 1))) = (fun l : ℕ => ((l : ℝ) + 2) * (2 / 5 : ℝ) ^ (l + 1)) := by
      ext l; rw [add_comm l (q + 1), hf_shift l]
    rw [this, tsum_linear_two_fifths.2]
  rw [htail_eq, Finset.sum_range_succ]
  have hfq : f q = 1 := by
    dsimp only [f]
    rw [sub_self, sub_self, abs_zero, add_zero, Int.natAbs_zero, pow_zero, mul_one]
  rw [hfq]
  have hhead_le : ∑ p ∈ Finset.range q, f p ≤ 16 / 9 := by
    let g : ℕ → ℝ := fun l => ((l : ℝ) + 2) * (2 / 5 : ℝ) ^ (l + 1)
    have hsum_eq : ∑ p ∈ Finset.range q, f p = ∑ l ∈ Finset.range q, g l := by
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro l hl
      have hlq : l < q := Finset.mem_range.mp hl
      simp only [f, g]
      have h1 : |(q : ℝ) - ((q - 1 - l : ℕ) : ℝ)| = (l : ℝ) + 1 := by
        have hsub : ((q - 1 - l : ℕ) : ℝ) = (q : ℝ) - 1 - (l : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
        rw [hsub, show (q : ℝ) - ((q : ℝ) - 1 - (l : ℝ)) = (l : ℝ) + 1 by ring,
          abs_of_nonneg (by positivity)]
      have h2 : Int.natAbs ((q : ℤ) - ((q - 1 - l : ℕ) : ℤ)) = l + 1 := by omega
      rw [h1, h2]; ring
    rw [hsum_eq, ← tsum_linear_two_fifths.2]
    exact tsum_linear_two_fifths.1.sum_le_tsum (Finset.range q) (fun _ _ => by positivity)
  linarith

private lemma pair_term_eq {n : ℕ} (hn : 0 < n) (h : ℕ → ℂ) {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ)
    (r : Fin n) (q p : ℕ) :
    ρ ^ (1 / (n : ℝ) - 1) *
      (cTerm n h ρ θ (q * n + r.val) * starRingEnd ℂ (cTerm n h ρ θ (p * n + r.val))).re =
    (aCoeff h (q * n + r.val) * starRingEnd ℂ (aCoeff h (p * n + r.val)) *
      Complex.exp (-Complex.I * ((((q : ℤ) - (p : ℤ) : ℤ) : ℝ) * θ : ℝ))).re *
    ρ ^ (-1 - ((((q * n + r.val + (p * n + r.val) : ℕ) : ℝ) - 1) / (n : ℝ))) := by
  simp only [cTerm, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I, neg_neg]
  have hre_mul :
      (aCoeff h (q * n + r.val) * ((ρ ^ (-(((q * n + r.val : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((((q * n + r.val : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) : ℂ)) *
        (starRingEnd ℂ (aCoeff h (p * n + r.val)) *
          ((ρ ^ (-(((p * n + r.val : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((((p * n + r.val : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) : ℂ)))) =
      (aCoeff h (q * n + r.val) * starRingEnd ℂ (aCoeff h (p * n + r.val)) *
        Complex.exp (-Complex.I * ((((q : ℤ) - (p : ℤ) : ℤ) : ℝ) * θ : ℝ))) *
      (((ρ ^ (-(((q * n + r.val : ℕ) : ℝ) / (n : ℝ))) *
          ρ ^ (-(((p * n + r.val : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)) := by
    have hexp_comb :
        Complex.exp (-Complex.I * ((((q * n + r.val : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((((p * n + r.val : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * ((((q : ℤ) - (p : ℤ) : ℤ) : ℝ) * θ : ℝ)) := by
      rw [← Complex.exp_add]
      congr 1
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      push_cast
      field_simp [hn_ne]
      ring
    calc _ = (aCoeff h (q * n + r.val) * starRingEnd ℂ (aCoeff h (p * n + r.val)) *
              (Complex.exp (-Complex.I * ((((q * n + r.val : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) : ℂ)) *
               Complex.exp (Complex.I * ((((p * n + r.val : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) : ℂ)))) *
              (((ρ ^ (-(((q * n + r.val : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
               ((ρ ^ (-(((p * n + r.val : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hexp_comb]; push_cast; rfl
  rw [hre_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hrpow :
      ρ ^ (1 / (n : ℝ) - 1) *
        (ρ ^ (-(((q * n + r.val : ℕ) : ℝ) / (n : ℝ))) *
         ρ ^ (-(((p * n + r.val : ℕ) : ℝ) / (n : ℝ)))) =
      ρ ^ (-1 - ((((q * n + r.val + (p * n + r.val) : ℕ) : ℝ) - 1) / (n : ℝ))) := by
    rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
    congr 1
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    field_simp [hn_ne]
    ring
  rw [← mul_assoc, mul_comm (ρ ^ (1 / (n : ℝ) - 1)), mul_assoc, hrpow]

private lemma norm_sq_tsum_eq {n : ℕ} (hn : 10 ≤ n) {h : ℕ → ℂ}
    (hsumm : Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2))
    (henergy : (∑' j : ℕ, ‖h (j + 2)‖ ^ 2) ≤ (n : ℝ) / Real.pi)
    {ρ : ℝ} (hρ : 1 < ρ) (θ : ℝ) (f : ℕ → ℕ) (hf_inj : Function.Injective f) :
    ‖∑' q : ℕ, cTerm n h ρ θ (f q)‖ ^ 2 =
      ∑' qp : ℕ × ℕ, (cTerm n h ρ θ (f qp.1) * starRingEnd ℂ (cTerm n h ρ θ (f qp.2))).re := by
  let u : ℕ → ℂ := fun q => cTerm n h ρ θ (f q)
  have hs1 : Summable (fun q : ℕ => ‖u q‖) := by
    simpa only [Function.comp_def, u] using
      (summable_norm_cTerm hn hsumm henergy hρ θ).comp_injective hf_inj
  have hprod_norm : Summable (fun qp : ℕ × ℕ => ‖u qp.1‖ * ‖u qp.2‖) :=
    hs1.mul_of_nonneg hs1 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hprod_summ : Summable (fun qp : ℕ × ℕ => u qp.1 * starRingEnd ℂ (u qp.2)) :=
    Summable.of_norm_bounded hprod_norm (fun qp => by
      rw [norm_mul, Complex.norm_conj])
  have hrow : ∀ q : ℕ, Summable (fun p : ℕ => u q * starRingEnd ℂ (u p)) := fun q =>
    Summable.of_norm_bounded (hs1.mul_left ‖u q‖) (fun p => by
      rw [norm_mul, Complex.norm_conj])
  have hmul : (∑' q : ℕ, u q) * (∑' p : ℕ, starRingEnd ℂ (u p)) =
      ∑' qp : ℕ × ℕ, u qp.1 * starRingEnd ℂ (u qp.2) := by
    rw [hprod_summ.tsum_prod' hrow, ← tsum_mul_right]
    apply tsum_congr; intro q
    dsimp only
    rw [tsum_mul_left]
  have hconj : starRingEnd ℂ (∑' q : ℕ, u q) = ∑' p : ℕ, starRingEnd ℂ (u p) :=
    (hs1.of_norm.hasSum.map (starRingEnd ℂ) Complex.continuous_conj).tsum_eq.symm
  have hre : (∑' qp : ℕ × ℕ, u qp.1 * starRingEnd ℂ (u qp.2)).re =
      ∑' qp : ℕ × ℕ, (u qp.1 * starRingEnd ℂ (u qp.2)).re :=
    (hprod_summ.hasSum.map Complex.reAddGroupHom Complex.continuous_re).tsum_eq.symm
  change ‖∑' q : ℕ, u q‖ ^ 2 = ∑' qp : ℕ × ℕ, (u qp.1 * starRingEnd ℂ (u qp.2)).re
  rw [← hre, ← hmul, ← hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

private noncomputable def weightW (n : ℕ) (q p : ℕ) : ℝ :=
  2 * (n : ℝ) * (1 + |(q : ℝ) - (p : ℝ)|) * (2 / 5 : ℝ) ^ Int.natAbs ((q : ℤ) - (p : ℤ))

private lemma h3_quad_bound {n : ℕ} (hn : 10 ≤ n) {h : ℕ → ℂ}
    (hsumm : Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2))
    (r : Fin n) (shift : ℕ) :
    Summable (fun qp : ℕ × ℕ =>
      ‖aCoeff h ((qp.1 + shift) * n + r.val)‖ * ‖aCoeff h ((qp.2 + shift) * n + r.val)‖ *
        weightW n (qp.1 + shift) (qp.2 + shift)) ∧
    (∑' qp : ℕ × ℕ,
      ‖aCoeff h ((qp.1 + shift) * n + r.val)‖ * ‖aCoeff h ((qp.2 + shift) * n + r.val)‖ *
        weightW n (qp.1 + shift) (qp.2 + shift)) ≤
      10 * (n : ℝ) * ∑' q : ℕ, ‖aCoeff h ((q + shift) * n + r.val)‖ ^ 2 := by
  have hn_pos : 0 < n := by omega
  have hW_symm : ∀ q p, weightW n q p = weightW n p q := fun q p => by
    simp only [weightW]
    rw [abs_sub_comm (q : ℝ) (p : ℝ), show (q : ℤ) - (p : ℤ) = -((p : ℤ) - (q : ℤ)) by ring,
      Int.natAbs_neg]
  have hW_row : ∀ q : ℕ, Summable (fun p : ℕ => weightW n q p) ∧ ∑' p : ℕ, weightW n q p ≤ 10 * (n : ℝ) := fun q => by
    have hr := row_sum_two_fifths q
    have hEq : (fun p : ℕ => weightW n q p) =
        (fun p : ℕ => (2 * (n : ℝ)) * ((1 + |(q : ℝ) - (p : ℝ)|) * (2 / 5 : ℝ) ^ Int.natAbs ((q : ℤ) - (p : ℤ)))) := by
      ext p; simp only [weightW]; ring
    rw [hEq]
    refine ⟨hr.1.mul_left _, ?_⟩
    rw [tsum_mul_left]
    nlinarith [hr.2]
  have ha_sq_summ : Summable (fun q : ℕ => ‖aCoeff h ((q + shift) * n + r.val)‖ ^ 2) := by
    have hfull : Summable (fun m : ℕ => ‖aCoeff h (m + 2)‖ ^ 2) := by
      simpa only [aCoeff] using hsumm
    have hfull0 : Summable (fun m : ℕ => ‖aCoeff h m‖ ^ 2) :=
      (summable_nat_add_iff 2).mp hfull
    exact by
      simpa only [Function.comp_def] using hfull0.comp_injective (fun a b hab => by
        have := Nat.eq_of_mul_eq_mul_right hn_pos (Nat.add_right_cancel hab)
        omega)
  have hrow_shift : ∀ q : ℕ, ∑' p : ℕ, weightW n (q + shift) (p + shift) ≤ 10 * (n : ℝ) := by
    intro q
    have hs := (hW_row (q + shift)).1
    have hsub : ∑' p : ℕ, weightW n (q + shift) (p + shift) ≤ ∑' p : ℕ, weightW n (q + shift) p := by
      rw [← hs.sum_add_tsum_nat_add shift]
      have hnn : 0 ≤ ∑ p ∈ Finset.range shift, weightW n (q + shift) p :=
        Finset.sum_nonneg (fun _ _ => by simp only [weightW]; positivity)
      linarith
    exact hsub.trans (hW_row (q + shift)).2
  have hAM : ∀ qp : ℕ × ℕ,
      ‖aCoeff h ((qp.1 + shift) * n + r.val)‖ * ‖aCoeff h ((qp.2 + shift) * n + r.val)‖ *
        weightW n (qp.1 + shift) (qp.2 + shift) ≤
      (1 / 2 : ℝ) * (‖aCoeff h ((qp.1 + shift) * n + r.val)‖ ^ 2 * weightW n (qp.1 + shift) (qp.2 + shift)) +
      (1 / 2 : ℝ) * (‖aCoeff h ((qp.2 + shift) * n + r.val)‖ ^ 2 * weightW n (qp.1 + shift) (qp.2 + shift)) := by
    intro ⟨q, p⟩
    have hW_nn : 0 ≤ weightW n (q + shift) (p + shift) := by simp only [weightW]; positivity
    have ham : ‖aCoeff h ((q + shift) * n + r.val)‖ * ‖aCoeff h ((p + shift) * n + r.val)‖ ≤
        (1 / 2 : ℝ) * ‖aCoeff h ((q + shift) * n + r.val)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖aCoeff h ((p + shift) * n + r.val)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖aCoeff h ((q + shift) * n + r.val)‖ - ‖aCoeff h ((p + shift) * n + r.val)‖)]
    have := mul_le_mul_of_nonneg_right ham hW_nn
    linarith
  have hs_left : Summable (fun qp : ℕ × ℕ =>
      ‖aCoeff h ((qp.1 + shift) * n + r.val)‖ ^ 2 * weightW n (qp.1 + shift) (qp.2 + shift)) := by
    rw [summable_prod_of_nonneg (fun _ => by simp only [weightW]; positivity)]
    refine ⟨fun q => ?_, ?_⟩
    · dsimp only
      have hrow_s : Summable (fun p : ℕ => weightW n (q + shift) (p + shift)) := by
        simpa only [Function.comp_def] using
          (hW_row (q + shift)).1.comp_injective (fun a b h => by omega)
      exact hrow_s.mul_left _
    · refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => by simp only [weightW]; positivity))
        (fun q => by dsimp only; rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hrow_shift q) (sq_nonneg _))
        (ha_sq_summ.mul_right (10 * (n : ℝ)))
  have hs_right : Summable (fun qp : ℕ × ℕ =>
      ‖aCoeff h ((qp.2 + shift) * n + r.val)‖ ^ 2 * weightW n (qp.1 + shift) (qp.2 + shift)) := by
    have hEq : (fun qp : ℕ × ℕ =>
        ‖aCoeff h ((qp.2 + shift) * n + r.val)‖ ^ 2 * weightW n (qp.1 + shift) (qp.2 + shift)) =
        (fun qp : ℕ × ℕ =>
        ‖aCoeff h ((qp.1 + shift) * n + r.val)‖ ^ 2 * weightW n (qp.1 + shift) (qp.2 + shift)) ∘ (Equiv.prodComm ℕ ℕ) := by
      ext ⟨q, p⟩; simp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap, hW_symm]
    rw [hEq]
    exact hs_left.comp_injective (Equiv.prodComm ℕ ℕ).injective
  have hs_main : Summable (fun qp : ℕ × ℕ =>
      ‖aCoeff h ((qp.1 + shift) * n + r.val)‖ * ‖aCoeff h ((qp.2 + shift) * n + r.val)‖ *
        weightW n (qp.1 + shift) (qp.2 + shift)) :=
    Summable.of_nonneg_of_le (fun _ => by simp only [weightW]; positivity) hAM
      ((hs_left.mul_left _).add (hs_right.mul_left _))
  refine ⟨hs_main, ?_⟩
  have hsum_eq : (∑' qp : ℕ × ℕ,
      ‖aCoeff h ((qp.2 + shift) * n + r.val)‖ ^ 2 * weightW n (qp.1 + shift) (qp.2 + shift)) =
      (∑' qp : ℕ × ℕ,
      ‖aCoeff h ((qp.1 + shift) * n + r.val)‖ ^ 2 * weightW n (qp.1 + shift) (qp.2 + shift)) := by
    have hEq : (fun qp : ℕ × ℕ =>
        ‖aCoeff h ((qp.2 + shift) * n + r.val)‖ ^ 2 * weightW n (qp.1 + shift) (qp.2 + shift)) =
        (fun qp : ℕ × ℕ =>
        (fun p' : ℕ × ℕ => ‖aCoeff h ((p'.1 + shift) * n + r.val)‖ ^ 2 * weightW n (p'.1 + shift) (p'.2 + shift))
          ((Equiv.prodComm ℕ ℕ) qp)) := by
      ext ⟨q, p⟩; simp only [Equiv.prodComm_apply, Prod.swap, hW_symm]
    rw [hEq]
    exact (Equiv.prodComm ℕ ℕ).tsum_eq
      (fun p' : ℕ × ℕ => ‖aCoeff h ((p'.1 + shift) * n + r.val)‖ ^ 2 * weightW n (p'.1 + shift) (p'.2 + shift))
  have hle1 : (∑' qp : ℕ × ℕ,
      ‖aCoeff h ((qp.1 + shift) * n + r.val)‖ * ‖aCoeff h ((qp.2 + shift) * n + r.val)‖ *
        weightW n (qp.1 + shift) (qp.2 + shift)) ≤
      ∑' qp : ℕ × ℕ, ‖aCoeff h ((qp.1 + shift) * n + r.val)‖ ^ 2 * weightW n (qp.1 + shift) (qp.2 + shift) := by
    have h1 := hs_main.tsum_le_tsum hAM ((hs_left.mul_left _).add (hs_right.mul_left _))
    have h2 := (hs_left.mul_left (1 / 2 : ℝ)).tsum_add (hs_right.mul_left (1 / 2 : ℝ))
    have h3 : (∑' qp : ℕ × ℕ, (1 / 2 : ℝ) * (‖aCoeff h ((qp.1 + shift) * n + r.val)‖ ^ 2 * weightW n (qp.1 + shift) (qp.2 + shift))) =
        (1 / 2 : ℝ) * ∑' qp : ℕ × ℕ, ‖aCoeff h ((qp.1 + shift) * n + r.val)‖ ^ 2 * weightW n (qp.1 + shift) (qp.2 + shift) :=
      tsum_mul_left
    have h4 : (∑' qp : ℕ × ℕ, (1 / 2 : ℝ) * (‖aCoeff h ((qp.2 + shift) * n + r.val)‖ ^ 2 * weightW n (qp.1 + shift) (qp.2 + shift))) =
        (1 / 2 : ℝ) * ∑' qp : ℕ × ℕ, ‖aCoeff h ((qp.2 + shift) * n + r.val)‖ ^ 2 * weightW n (qp.1 + shift) (qp.2 + shift) :=
      tsum_mul_left
    linarith
  have hle2 : (∑' qp : ℕ × ℕ,
      ‖aCoeff h ((qp.1 + shift) * n + r.val)‖ ^ 2 * weightW n (qp.1 + shift) (qp.2 + shift)) ≤
      10 * (n : ℝ) * ∑' q : ℕ, ‖aCoeff h ((q + shift) * n + r.val)‖ ^ 2 := by
    have hrow_s : ∀ q : ℕ, Summable (fun p : ℕ =>
        ‖aCoeff h ((q + shift) * n + r.val)‖ ^ 2 * weightW n (q + shift) (p + shift)) := fun q => by
      have hs : Summable (fun p : ℕ => weightW n (q + shift) (p + shift)) := by
        simpa only [Function.comp_def] using
          (hW_row (q + shift)).1.comp_injective (fun a b h => by omega)
      exact hs.mul_left _
    rw [hs_left.tsum_prod' hrow_s]
    rw [← tsum_mul_left]
    apply Summable.tsum_le_tsum
    · intro q
      dsimp only
      rw [tsum_mul_left]
      calc ‖aCoeff h ((q + shift) * n + r.val)‖ ^ 2 * ∑' p : ℕ, weightW n (q + shift) (p + shift)
          ≤ ‖aCoeff h ((q + shift) * n + r.val)‖ ^ 2 * (10 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (hrow_shift q) (sq_nonneg _)
        _ = 10 * (n : ℝ) * ‖aCoeff h ((q + shift) * n + r.val)‖ ^ 2 := by ring
    · exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => by simp only [weightW]; positivity))
        (fun q => by dsimp only; rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (hrow_shift q) (sq_nonneg _))
        (ha_sq_summ.mul_right (10 * (n : ℝ)))
    · exact ha_sq_summ.mul_left _
  exact hle1.trans hle2

private lemma h3_energy_split {n : ℕ} (hn : 10 ≤ n) {h : ℕ → ℂ}
    (hsumm : Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2))
    (henergy : (∑' j : ℕ, ‖h (j + 2)‖ ^ 2) ≤ (n : ℝ) / Real.pi) :
    let r0 : Fin n := ⟨0, by omega⟩
    (∑' q : ℕ, ‖aCoeff h ((q + 1) * n + r0.val)‖ ^ 2) +
    ∑ r ∈ Finset.univ.erase r0, (∑' q : ℕ, ‖aCoeff h (q * n + r.val)‖ ^ 2) ≤
      (n : ℝ) / Real.pi := by
  intro r0
  have hn_pos : 0 < n := by omega
  let b : ℕ → ℝ := fun m => if m = 0 then 0 else ‖aCoeff h m‖ ^ 2
  have hb_summ : Summable b := by
    have h2 : Summable (fun j : ℕ => b (j + 2)) := by
      have hEq : (fun j : ℕ => b (j + 2)) = (fun j : ℕ => ‖h (j + 2)‖ ^ 2) := by
        ext j; simp [b, aCoeff]
      rw [hEq]; exact hsumm
    exact (summable_nat_add_iff 2).mp h2
  have hb_tsum : ∑' m : ℕ, b m = ∑' j : ℕ, ‖h (j + 2)‖ ^ 2 := by
    have hb1 : Summable (fun m : ℕ => b (m + 1)) := by
      simpa only [Function.comp_def] using hb_summ.comp_injective Nat.succ_injective
    rw [hb_summ.tsum_eq_zero_add, hb1.tsum_eq_zero_add]
    have h0 : b 0 = 0 := by simp [b]
    have h1 : b 1 = 0 := by simp [b, aCoeff]
    rw [h0, h1, zero_add, zero_add]
    apply tsum_congr; intro j; simp [b, aCoeff]
  let e : Fin n × ℕ ≃ ℕ :=
    { toFun := fun rq => rq.2 * n + rq.1.val
      invFun := fun m => (⟨m % n, Nat.mod_lt m hn_pos⟩, m / n)
      left_inv := fun ⟨r, q⟩ => by
        ext
        · dsimp only; rw [Nat.mul_add_mod_of_lt r.isLt]
        · dsimp only; rw [mul_comm q n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt r.isLt, add_zero]
      right_inv := fun m => by dsimp only; rw [mul_comm, Nat.div_add_mod] }
  have hreidx : ∑' m : ℕ, b m = ∑ r : Fin n, ∑' q : ℕ, b (q * n + r.val) := by
    rw [← e.tsum_eq b]
    have hps : Summable (fun rq : Fin n × ℕ => b (e rq)) :=
      hb_summ.comp_injective e.injective
    have hps_r : ∀ r : Fin n, Summable (fun q : ℕ => b (e (r, q))) := fun r =>
      hps.comp_injective (Prod.mk_right_injective r)
    rw [hps.tsum_prod' hps_r, tsum_fintype]
    rfl
  rw [← Finset.add_sum_erase Finset.univ (fun r => ∑' q : ℕ, b (q * n + r.val)) (Finset.mem_univ r0)] at hreidx
  have hr0_eq : ∑' q : ℕ, b (q * n + r0.val) = ∑' q : ℕ, ‖aCoeff h ((q + 1) * n + r0.val)‖ ^ 2 := by
    have hs0 : Summable (fun q : ℕ => b (q * n + r0.val)) := by
      simpa only [Function.comp_def] using
        hb_summ.comp_injective (fun a b h => Nat.eq_of_mul_eq_mul_right hn_pos (Nat.add_right_cancel h))
    rw [hs0.tsum_eq_zero_add]
    have h0 : b (0 * n + r0.val) = 0 := by simp [b, r0]
    rw [h0, zero_add]
    apply tsum_congr; intro q
    have hne : (q + 1) * n + r0.val ≠ 0 := by simp only [r0]; nlinarith
    simp only [b, if_neg hne]
  have hrother_eq : ∀ r ∈ Finset.univ.erase r0,
      ∑' q : ℕ, b (q * n + r.val) = ∑' q : ℕ, ‖aCoeff h (q * n + r.val)‖ ^ 2 := by
    intro r hr
    have hrne : r.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hr).1 (Fin.ext h0)
    apply tsum_congr; intro q
    have hne : q * n + r.val ≠ 0 := by omega
    simp only [b, if_neg hne]
  rw [hr0_eq, Finset.sum_congr rfl hrother_eq] at hreidx
  linarith [hb_tsum, henergy]

private lemma h3_pair_bound {n : ℕ} (hn : 10 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    (hτ3 : 3 * τ ≤ 1 / 2) (h : ℕ → ℂ) (r : Fin n) (q p : ℕ)
    (hr0_cond : r.val = 0 → 1 ≤ q ∧ 1 ≤ p) :
    let x : ℝ := 1 / (n : ℝ)
    let s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
    let TP : ℝ → ℝ → ℝ := fun ρ θ =>
      ρ ^ (x - 1) *
        (cTerm n h ρ θ (q * n + r.val) * starRingEnd ℂ (cTerm n h ρ θ (p * n + r.val))).re
    (∫ ρ in Set.Ioo s τ⁻¹,
      (TP ρ (Real.arcsin (τ * ρ)) + TP ρ (Real.pi - Real.arcsin (τ * ρ))) /
        Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) -
    (∫ ρ in Set.Ioi (3 : ℝ), (TP ρ 0 + TP ρ Real.pi)) ≤
      2 * τ * s ^ (1 + x) * (‖aCoeff h (q * n + r.val)‖ * ‖aCoeff h (p * n + r.val)‖) *
        weightW n q p := by
  intro x s TP
  have hn_pos : 0 < n := by omega
  have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_posR : (0 : ℝ) < n := by positivity
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 10 := by
    simp only [x]; rw [one_div_le_one_div hn_posR (by norm_num)]; exact hn'
  have hs0 : 0 < s := by positivity
  have hs_gt : (5 / 2 : ℝ) < s := by
    simp only [s]
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have hsq : (5 / 2 * Real.sqrt (1 + 9 * τ ^ 2)) ^ 2 < (3 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have hs1 : 1 < s := by linarith
  by_cases hzero : aCoeff h (q * n + r.val) = 0 ∨ aCoeff h (p * n + r.val) = 0
  · have hTP_zero : ∀ ρ θ, TP ρ θ = 0 := by
      intro ρ θ
      simp only [TP, cTerm]
      rcases hzero with hz | hz <;> simp [hz]
    have hC0 : ∫ ρ in Set.Ioo s τ⁻¹,
        (TP ρ (Real.arcsin (τ * ρ)) + TP ρ (Real.pi - Real.arcsin (τ * ρ))) /
          Real.sqrt (1 - τ ^ 2 * ρ ^ 2) = 0 := by simp [hTP_zero]
    have hS0 : ∫ ρ in Set.Ioi (3 : ℝ), (TP ρ 0 + TP ρ Real.pi) = 0 := by simp [hTP_zero]
    rw [hC0, hS0, sub_self]
    simp only [weightW]; positivity
  · push Not at hzero
    have hj_ne1 : q * n + r.val ≠ 1 := fun h1 => hzero.1 (by rw [h1]; rfl)
    have hk_ne1 : p * n + r.val ≠ 1 := fun h1 => hzero.2 (by rw [h1]; rfl)
    have hj_ge2 : 2 ≤ q * n + r.val := by
      by_cases h0 : r.val = 0
      · have := (hr0_cond h0).1; nlinarith
      · omega
    have hk_ge2 : 2 ≤ p * n + r.val := by
      by_cases h0 : r.val = 0
      · have := (hr0_cond h0).2; nlinarith
      · omega
    let v : ℝ := ((((q * n + r.val + (p * n + r.val) : ℕ) : ℝ) - 1) / (n : ℝ))
    by_cases hdiag : q = 0 ∧ p = 0 ∧ 2 * r.val ≤ n + 1
    · rcases hdiag with ⟨rfl, rfl, h2r⟩
      have hv_pos : 0 < v := by
        simp only [v]
        have : (2 : ℝ) ≤ r.val := by exact_mod_cast (by omega : 2 ≤ r.val)
        have : (0 : ℝ) < (0 * n + r.val + (0 * n + r.val) : ℕ) - 1 := by push_cast; linarith
        positivity
      have hv_le1 : v ≤ 1 := by
        simp only [v]
        rw [div_le_one hn_posR]
        have : ((2 * r.val : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast h2r
        push_cast at this ⊢; linarith
      have hC_diag : ∫ ρ in Set.Ioo s τ⁻¹,
          (TP ρ (Real.arcsin (τ * ρ)) + TP ρ (Real.pi - Real.arcsin (τ * ρ))) /
            Real.sqrt (1 - τ ^ 2 * ρ ^ 2) =
          2 * ‖aCoeff h r.val‖ ^ 2 * ∫ ρ in Set.Ioo s τ⁻¹, ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioo
        intro ρ hρ
        have hρ0 : 0 < ρ := hs0.trans hρ.1
        dsimp only [TP, x]
        rw [pair_term_eq hn_pos h hρ0 (Real.arcsin (τ * ρ)) r 0 0,
          pair_term_eq hn_pos h hρ0 (Real.pi - Real.arcsin (τ * ρ)) r 0 0]
        simp only [zero_mul, zero_add, CharP.cast_eq_zero, sub_self, Int.cast_zero,
          Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        simp only [v, zero_mul, zero_add]
        ring
      have hS_diag : ∫ ρ in Set.Ioi (3 : ℝ), (TP ρ 0 + TP ρ Real.pi) =
          2 * ‖aCoeff h r.val‖ ^ 2 * ∫ ρ in Set.Ioi (3 : ℝ), ρ ^ (-1 - v) := by
        rw [← integral_const_mul]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro ρ hρ
        have hρ0 : 0 < ρ := by linarith [Set.mem_Ioi.mp hρ]
        dsimp only [TP, x]
        rw [pair_term_eq hn_pos h hρ0 0 r 0 0, pair_term_eq hn_pos h hρ0 Real.pi r 0 0]
        simp only [zero_mul, zero_add, CharP.cast_eq_zero, sub_self, Int.cast_zero,
          Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        simp only [v, zero_mul, zero_add]
        ring
      rw [hC_diag, hS_diag]
      have hle0 : 2 * ‖aCoeff h r.val‖ ^ 2 * (∫ ρ in Set.Ioo s τ⁻¹, ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) -
          2 * ‖aCoeff h r.val‖ ^ 2 * (∫ ρ in Set.Ioi (3 : ℝ), ρ ^ (-1 - v)) ≤ 0 := by
        rw [← mul_sub]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (sub_nonpos.mpr (curved_diag_le_straight hτ hv_pos hv_le1))
      exact hle0.trans (by simp only [weightW]; positivity)
    · have hjk_ge : n + 2 ≤ q * n + r.val + (p * n + r.val) := by
        by_cases hqp : q = 0 ∧ p = 0
        · rcases hqp with ⟨rfl, rfl⟩
          have : ¬ (2 * r.val ≤ n + 1) := fun h2r => hdiag ⟨rfl, rfl, h2r⟩
          omega
        · rcases Nat.eq_zero_or_pos q with rfl | hq
          · have : 1 ≤ p := by omega
            nlinarith
          · nlinarith
      have hv_ge : 1 + x ≤ v := by
        simp only [v, x]
        have h1 : (n : ℝ) + 1 ≤ ((q * n + r.val + (p * n + r.val) : ℕ) : ℝ) - 1 := by
          have hcast : ((n + 2 : ℕ) : ℝ) ≤ ((q * n + r.val + (p * n + r.val) : ℕ) : ℝ) :=
            Nat.cast_le.mpr hjk_ge
          have h2 : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; rfl
          linarith
        have h2 : ((n : ℝ) + 1) / (n : ℝ) ≤ (((q * n + r.val + (p * n + r.val) : ℕ) : ℝ) - 1) / (n : ℝ) :=
          div_le_div_of_nonneg_right h1 hn_posR.le
        have h3 : ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) := by field_simp [hn_posR.ne']
        linarith
      have hv1 : 1 < v := by linarith
      have htwo := curvature_two_arms (τ := τ) (v := v) (m := (q : ℤ) - (p : ℤ))
        (z := aCoeff h (q * n + r.val) * starRingEnd ℂ (aCoeff h (p * n + r.val))) hτ hτ3 hv1
      have hC_eq : ∫ ρ in Set.Ioo s τ⁻¹,
          (TP ρ (Real.arcsin (τ * ρ)) + TP ρ (Real.pi - Real.arcsin (τ * ρ))) /
            Real.sqrt (1 - τ ^ 2 * ρ ^ 2) =
          ∫ ρ in Set.Ioo s τ⁻¹,
            ((aCoeff h (q * n + r.val) * starRingEnd ℂ (aCoeff h (p * n + r.val)) *
                Complex.exp (-Complex.I * ((((q : ℤ) - (p : ℤ) : ℤ) : ℝ) * Real.arcsin (τ * ρ) : ℝ))).re +
             (aCoeff h (q * n + r.val) * starRingEnd ℂ (aCoeff h (p * n + r.val)) *
                Complex.exp (-Complex.I * ((((q : ℤ) - (p : ℤ) : ℤ) : ℝ) * (Real.pi - Real.arcsin (τ * ρ)) : ℝ))).re) *
              (ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro ρ hρ
        have hρ0 : 0 < ρ := hs0.trans hρ.1
        dsimp only [TP, x]
        rw [pair_term_eq hn_pos h hρ0 (Real.arcsin (τ * ρ)) r q p,
          pair_term_eq hn_pos h hρ0 (Real.pi - Real.arcsin (τ * ρ)) r q p]
        simp only [v]
        ring
      have hS_eq : ∫ ρ in Set.Ioi (3 : ℝ), (TP ρ 0 + TP ρ Real.pi) =
          ∫ ρ in Set.Ioi (3 : ℝ),
            ((aCoeff h (q * n + r.val) * starRingEnd ℂ (aCoeff h (p * n + r.val)) *
                Complex.exp (-Complex.I * ((((q : ℤ) - (p : ℤ) : ℤ) : ℝ) * 0 : ℝ))).re +
             (aCoeff h (q * n + r.val) * starRingEnd ℂ (aCoeff h (p * n + r.val)) *
                Complex.exp (-Complex.I * ((((q : ℤ) - (p : ℤ) : ℤ) : ℝ) * Real.pi : ℝ))).re) *
              ρ ^ (-1 - v) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro ρ hρ
        have hρ0 : 0 < ρ := by linarith [Set.mem_Ioi.mp hρ]
        dsimp only [TP, x]
        rw [pair_term_eq hn_pos h hρ0 0 r q p, pair_term_eq hn_pos h hρ0 Real.pi r q p]
        simp only [v]
        ring
      rw [hC_eq, hS_eq]
      have hK_le : 1 + 1 / v + (1 + Real.pi * |((((q : ℤ) - (p : ℤ) : ℤ) : ℝ))| / 2) / min (v - 1) 1 ≤
          2 * (n : ℝ) * (1 + |(q : ℝ) - (p : ℝ)|) := by
        have h1v : 1 / v ≤ 1 := by rw [div_le_one (by linarith)]; exact hv1.le
        have hmin : x ≤ min (v - 1) 1 := le_min (by linarith) (by linarith)
        have habs : |((((q : ℤ) - (p : ℤ) : ℤ) : ℝ))| = |(q : ℝ) - (p : ℝ)| := by push_cast; rfl
        rw [habs]
        have hnum : 1 + Real.pi * |(q : ℝ) - (p : ℝ)| / 2 ≤ 1 + 2 * |(q : ℝ) - (p : ℝ)| := by
          nlinarith [Real.pi_lt_four, abs_nonneg ((q : ℝ) - (p : ℝ))]
        have hdiv : (1 + Real.pi * |(q : ℝ) - (p : ℝ)| / 2) / min (v - 1) 1 ≤
            (1 + 2 * |(q : ℝ) - (p : ℝ)|) / x :=
          div_le_div₀ (by positivity) hnum hx0 hmin
        have hdiv_eq : (1 + 2 * |(q : ℝ) - (p : ℝ)|) / x = (n : ℝ) * (1 + 2 * |(q : ℝ) - (p : ℝ)|) := by
          simp only [x]; field_simp [hn_posR.ne']
        rw [hdiv_eq] at hdiv
        nlinarith [abs_nonneg ((q : ℝ) - (p : ℝ))]
      have hs_v : s ^ (1 - v) ≤ s ^ (1 + x) * (2 / 5 : ℝ) ^ Int.natAbs ((q : ℤ) - (p : ℤ)) := by
        have hsplit : s ^ (1 - v) =
            s ^ (1 + x) * s ^ (-(((q * n + r.val + (p * n + r.val) : ℕ) : ℝ) / (n : ℝ))) := by
          rw [← Real.rpow_add hs0]; congr 1; simp only [v, x]; ring
        rw [hsplit]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hge_l : (Int.natAbs ((q : ℤ) - (p : ℤ)) : ℝ) ≤
            ((q * n + r.val + (p * n + r.val) : ℕ) : ℝ) / (n : ℝ) := by
          rw [le_div_iff₀ hn_posR]
          have hnat : Int.natAbs ((q : ℤ) - (p : ℤ)) ≤ q + p := by omega
          have hnatR : (Int.natAbs ((q : ℤ) - (p : ℤ)) : ℝ) ≤ (q : ℝ) + (p : ℝ) := by
            exact_mod_cast hnat
          push_cast
          nlinarith [Nat.cast_nonneg (α := ℝ) r.val]
        calc s ^ (-(((q * n + r.val + (p * n + r.val) : ℕ) : ℝ) / (n : ℝ)))
            ≤ s ^ (-(Int.natAbs ((q : ℤ) - (p : ℤ)) : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hs1.le (by linarith)
          _ = (s⁻¹) ^ Int.natAbs ((q : ℤ) - (p : ℤ)) := by
              rw [Real.rpow_neg hs0.le, Real.rpow_natCast, inv_pow]
          _ ≤ (2 / 5 : ℝ) ^ Int.natAbs ((q : ℤ) - (p : ℤ)) :=
              pow_le_pow_left₀ (by positivity) (by rw [inv_le_comm₀ hs0 (by norm_num)]; norm_num; linarith) _
      have hnorm_z : ‖aCoeff h (q * n + r.val) * starRingEnd ℂ (aCoeff h (p * n + r.val))‖ =
          ‖aCoeff h (q * n + r.val)‖ * ‖aCoeff h (p * n + r.val)‖ := by
        rw [norm_mul, Complex.norm_conj]
      let K : ℝ := 1 + 1 / v + (1 + Real.pi * |((((q : ℤ) - (p : ℤ) : ℤ) : ℝ))| / 2) / min (v - 1) 1
      have hK_nn : 0 ≤ K := by
        have : 0 < min (v - 1) 1 := lt_min (by linarith) zero_lt_one
        simp only [K]; positivity
      have htwo' : |(∫ ρ in Set.Ioo s τ⁻¹,
            ((aCoeff h (q * n + r.val) * starRingEnd ℂ (aCoeff h (p * n + r.val)) *
                Complex.exp (-Complex.I * ((((q : ℤ) - (p : ℤ) : ℤ) : ℝ) * Real.arcsin (τ * ρ) : ℝ))).re +
             (aCoeff h (q * n + r.val) * starRingEnd ℂ (aCoeff h (p * n + r.val)) *
                Complex.exp (-Complex.I * ((((q : ℤ) - (p : ℤ) : ℤ) : ℝ) * (Real.pi - Real.arcsin (τ * ρ)) : ℝ))).re) *
              (ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2))) -
          (∫ ρ in Set.Ioi (3 : ℝ),
            ((aCoeff h (q * n + r.val) * starRingEnd ℂ (aCoeff h (p * n + r.val)) *
                Complex.exp (-Complex.I * ((((q : ℤ) - (p : ℤ) : ℤ) : ℝ) * 0 : ℝ))).re +
             (aCoeff h (q * n + r.val) * starRingEnd ℂ (aCoeff h (p * n + r.val)) *
                Complex.exp (-Complex.I * ((((q : ℤ) - (p : ℤ) : ℤ) : ℝ) * Real.pi : ℝ))).re) *
              ρ ^ (-1 - v))| ≤
          2 * (‖aCoeff h (q * n + r.val)‖ * ‖aCoeff h (p * n + r.val)‖) * τ * s ^ (1 - v) * K := by
        simpa only [hnorm_z] using htwo
      calc _ ≤ |_| := le_abs_self _
        _ ≤ 2 * (‖aCoeff h (q * n + r.val)‖ * ‖aCoeff h (p * n + r.val)‖) * τ * s ^ (1 - v) * K := htwo'
        _ = (2 * τ * (‖aCoeff h (q * n + r.val)‖ * ‖aCoeff h (p * n + r.val)‖)) * (s ^ (1 - v) * K) := by ring
        _ ≤ (2 * τ * (‖aCoeff h (q * n + r.val)‖ * ‖aCoeff h (p * n + r.val)‖)) *
            ((s ^ (1 + x) * (2 / 5 : ℝ) ^ Int.natAbs ((q : ℤ) - (p : ℤ))) *
              (2 * (n : ℝ) * (1 + |(q : ℝ) - (p : ℝ)|))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hs_v hK_le hK_nn (by positivity)) (by positivity)
        _ = 2 * τ * s ^ (1 + x) * (‖aCoeff h (q * n + r.val)‖ * ‖aCoeff h (p * n + r.val)‖) * weightW n q p := by
            simp only [weightW]; ring

private lemma h3_b3_term_bound {n : ℕ} (hn : 10 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    (hτ3 : 3 * τ ≤ 1 / 2) {h : ℕ → ℂ}
    (hsumm : Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2))
    (henergy : (∑' j : ℕ, ‖h (j + 2)‖ ^ 2) ≤ (n : ℝ) / Real.pi) (q : ℕ) :
    let x : ℝ := 1 / (n : ℝ)
    let s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
    let H : ℝ := Real.sqrt ((n : ℝ) / Real.pi)
    let T3q : ℝ → ℝ → ℝ := fun ρ θ => 2 * ρ ^ (x - 1) * (cTerm n h ρ θ ((q + 2) * n)).re
    (∫ ρ in Set.Ioo s τ⁻¹,
      (T3q ρ (Real.arcsin (τ * ρ)) + T3q ρ (Real.pi - Real.arcsin (τ * ρ))) /
        Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) -
    (∫ r in Set.Ioi (3 : ℝ), (T3q r 0 + T3q r Real.pi)) ≤
      4 * H * τ * s ^ (1 + x) * (5 * ((q : ℝ) + 2) * (2 / 5 : ℝ) ^ (q + 2)) := by
  intro x s H T3q
  have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_posR : (0 : ℝ) < n := by positivity
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 10 := by
    simp only [x]; rw [one_div_le_one_div hn_posR (by norm_num)]; exact hn'
  have hs0 : 0 < s := by positivity
  have hs_gt : (5 / 2 : ℝ) < s := by
    simp only [s]
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have hsq : (5 / 2 * Real.sqrt (1 + 9 * τ ^ 2)) ^ 2 < (3 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have hH_le : ∀ m : ℕ, ‖aCoeff h m‖ ≤ H := norm_aCoeff_le hn hsumm henergy
  let v : ℝ := (q : ℝ) + 2 - x
  have hv1 : 1 < v := by simp only [v]; linarith [Nat.cast_nonneg (α := ℝ) q]
  have htwo := curvature_two_arms (τ := τ) (v := v) (m := ((q + 2 : ℕ) : ℤ))
    (z := 2 * aCoeff h ((q + 2) * n)) hτ hτ3 hv1
  have hre_pt : ∀ (ρ : ℝ), 0 < ρ → ∀ θ : ℝ,
      T3q ρ θ =
      (2 * aCoeff h ((q + 2) * n) *
        Complex.exp (-Complex.I * (((((q + 2 : ℕ) : ℤ) : ℝ) * θ : ℝ)))).re * ρ ^ (-1 - v) := by
    intro ρ hρ θ
    dsimp only [T3q, cTerm]
    have hdiv : (((q + 2) * n : ℕ) : ℝ) / (n : ℝ) = (q : ℝ) + 2 := by
      push_cast; field_simp [hn_posR.ne']
    have hmul : (((q + 2) * n : ℕ) : ℝ) * θ / (n : ℝ) = ((q : ℝ) + 2) * θ := by
      push_cast; field_simp [hn_posR.ne']
    rw [hdiv, hmul]
    have h1 : aCoeff h ((q + 2) * n) * ((ρ ^ (-((q : ℝ) + 2)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (((((q : ℝ) + 2) * θ : ℝ) : ℂ))) =
        (aCoeff h ((q + 2) * n) * Complex.exp (-Complex.I * (((((q + 2 : ℕ) : ℤ) : ℝ) * θ : ℝ)))) *
        ((ρ ^ (-((q : ℝ) + 2)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have h2 : (2 * aCoeff h ((q + 2) * n) *
        Complex.exp (-Complex.I * (((((q + 2 : ℕ) : ℤ) : ℝ) * θ : ℝ)))).re =
        2 * (aCoeff h ((q + 2) * n) *
          Complex.exp (-Complex.I * (((((q + 2 : ℕ) : ℤ) : ℝ) * θ : ℝ)))).re := by
      rw [mul_assoc, Complex.mul_re]; simp
    rw [h2]
    have hrpow : ρ ^ (x - 1) * ρ ^ (-((q : ℝ) + 2)) = ρ ^ (-1 - v) := by
      rw [← Real.rpow_add hρ]; congr 1; simp only [v]; ring
    rw [mul_assoc, ← mul_assoc (ρ ^ (x - 1)), mul_comm (ρ ^ (x - 1)), mul_assoc, hrpow, mul_assoc]
  have hC_eq : ∫ ρ in Set.Ioo s τ⁻¹,
      (T3q ρ (Real.arcsin (τ * ρ)) + T3q ρ (Real.pi - Real.arcsin (τ * ρ))) /
        Real.sqrt (1 - τ ^ 2 * ρ ^ 2) =
      ∫ ρ in Set.Ioo s τ⁻¹,
        ((2 * aCoeff h ((q + 2) * n) * Complex.exp (-Complex.I * (((((q + 2 : ℕ) : ℤ) : ℝ) * Real.arcsin (τ * ρ) : ℝ)))).re +
         (2 * aCoeff h ((q + 2) * n) * Complex.exp (-Complex.I * (((((q + 2 : ℕ) : ℤ) : ℝ) * (Real.pi - Real.arcsin (τ * ρ)) : ℝ)))).re) *
          (ρ ^ (-1 - v) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro ρ hρ
    have hρ0 : 0 < ρ := hs0.trans hρ.1
    dsimp only
    rw [hre_pt ρ hρ0 (Real.arcsin (τ * ρ)), hre_pt ρ hρ0 (Real.pi - Real.arcsin (τ * ρ))]
    ring
  have hS_eq : ∫ r in Set.Ioi (3 : ℝ), (T3q r 0 + T3q r Real.pi) =
      ∫ r in Set.Ioi (3 : ℝ),
        ((2 * aCoeff h ((q + 2) * n) * Complex.exp (-Complex.I * (((((q + 2 : ℕ) : ℤ) : ℝ) * 0 : ℝ)))).re +
         (2 * aCoeff h ((q + 2) * n) * Complex.exp (-Complex.I * (((((q + 2 : ℕ) : ℤ) : ℝ) * Real.pi : ℝ)))).re) *
          r ^ (-1 - v) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr0 : 0 < r := by linarith [Set.mem_Ioi.mp hr]
    dsimp only
    rw [hre_pt r hr0 0, hre_pt r hr0 Real.pi]
    ring
  rw [hC_eq, hS_eq]
  have hK_le : 1 + 1 / v + (1 + Real.pi * |((((q + 2 : ℕ) : ℤ) : ℝ))| / 2) / min (v - 1) 1 ≤
      5 * ((q : ℝ) + 2) := by
    have h1v : 1 / v ≤ 1 := by rw [div_le_one (by linarith)]; exact hv1.le
    have hmin : (5 / 6 : ℝ) ≤ min (v - 1) 1 := by
      apply le_min
      · simp only [v]; linarith [Nat.cast_nonneg (α := ℝ) q]
      · norm_num
    have habs : |((((q + 2 : ℕ) : ℤ) : ℝ))| = (q : ℝ) + 2 := by
      push_cast; exact abs_of_nonneg (by positivity)
    rw [habs]
    have hnum : 1 + Real.pi * ((q : ℝ) + 2) / 2 ≤ 1 + 2 * ((q : ℝ) + 2) := by
      nlinarith [Real.pi_lt_four, Nat.cast_nonneg (α := ℝ) q]
    have hdiv_le : (1 + Real.pi * ((q : ℝ) + 2) / 2) / min (v - 1) 1 ≤
        (1 + 2 * ((q : ℝ) + 2)) / (5 / 6) :=
      div_le_div₀ (by positivity) hnum (by norm_num) hmin
    linarith [Nat.cast_nonneg (α := ℝ) q]
  have hs_v : s ^ (1 - v) ≤ s ^ (1 + x) * (2 / 5 : ℝ) ^ (q + 2) := by
    have hsplit : s ^ (1 - v) = s ^ (1 + x) * s ^ (-((q + 2 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hs0]; congr 1; simp only [v]; push_cast; ring
    rw [hsplit]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.rpow_neg hs0.le, Real.rpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (by rw [inv_le_comm₀ hs0 (by norm_num)]; norm_num; linarith) _
  have hnorm_z : ‖(2 : ℂ) * aCoeff h ((q + 2) * n)‖ ≤ 2 * H := by
    rw [norm_mul, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (hH_le _) (by norm_num)
  calc _ ≤ |_| := le_abs_self _
    _ ≤ 2 * ‖(2 : ℂ) * aCoeff h ((q + 2) * n)‖ * τ * s ^ (1 - v) * _ := htwo
    _ ≤ 2 * (2 * H) * τ * (s ^ (1 + x) * (2 / 5 : ℝ) ^ (q + 2)) * (5 * ((q : ℝ) + 2)) := by
        have hA : 2 * ‖(2 : ℂ) * aCoeff h ((q + 2) * n)‖ * τ ≤ 2 * (2 * H) * τ := by
          nlinarith [hnorm_z]
        have hB : s ^ (1 - v) * (1 + 1 / v + (1 + Real.pi * |((((q + 2 : ℕ) : ℤ) : ℝ))| / 2) / min (v - 1) 1) ≤
            (s ^ (1 + x) * (2 / 5 : ℝ) ^ (q + 2)) * (5 * ((q : ℝ) + 2)) := by
          apply mul_le_mul hs_v hK_le _ (by positivity)
          have : 0 < min (v - 1) 1 := lt_min (by linarith) zero_lt_one
          positivity
        calc 2 * ‖(2 : ℂ) * aCoeff h ((q + 2) * n)‖ * τ * s ^ (1 - v) * _
            = (2 * ‖(2 : ℂ) * aCoeff h ((q + 2) * n)‖ * τ) *
              (s ^ (1 - v) * _) := by ring
          _ ≤ (2 * (2 * H) * τ) * ((s ^ (1 + x) * (2 / 5 : ℝ) ^ (q + 2)) * (5 * ((q : ℝ) + 2))) :=
              mul_le_mul hA hB (by
                have : 0 < min (v - 1) 1 := lt_min (by linarith) zero_lt_one
                positivity) (by positivity)
          _ = _ := by ring
    _ = 4 * H * τ * s ^ (1 + x) * (5 * ((q : ℝ) + 2) * (2 / 5 : ℝ) ^ (q + 2)) := by ring

private lemma h3_e_decomp {n : ℕ} (hn : 10 ≤ n) {h : ℕ → ℂ}
    (hsumm : Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2))
    (henergy : (∑' j : ℕ, ‖h (j + 2)‖ ^ 2) ≤ (n : ℝ) / Real.pi)
    {ρ : ℝ} (hρ : 1 < ρ) (θ : ℝ) :
    let x : ℝ := 1 / (n : ℝ)
    let r0 : Fin n := ⟨0, by omega⟩
    let E : ℝ → ℝ → ℝ := fun ρ θ =>
      (ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
        ∑ ν : Fin n,
          ‖(1 : ℂ) + ∑' j : ℕ,
            h (j + 2) *
              ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
              Complex.exp (-Complex.I *
                ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
                  (n : ℝ) : ℝ) : ℂ))‖ ^ 2 -
      ρ ^ (1 / (n : ℝ) - 1)
    let T1 : ℝ → ℝ → ℝ := fun ρ θ => 2 * ρ ^ (x - 1) * (cTerm n h ρ θ n).re
    let T3 : ℕ → ℝ → ℝ → ℝ := fun q ρ θ => 2 * ρ ^ (x - 1) * (cTerm n h ρ θ ((q + 2) * n)).re
    let TP : Fin n → ℕ × ℕ → ℝ → ℝ → ℝ := fun r qp ρ θ =>
      ρ ^ (x - 1) *
        (cTerm n h ρ θ (qp.1 * n + r.val) * starRingEnd ℂ (cTerm n h ρ θ (qp.2 * n + r.val))).re
    let TP0 : ℕ × ℕ → ℝ → ℝ → ℝ := fun qp ρ θ => TP r0 (qp.1 + 1, qp.2 + 1) ρ θ
    E ρ θ = T1 ρ θ + (∑' q : ℕ, T3 q ρ θ) + (∑' qp : ℕ × ℕ, TP0 qp ρ θ) +
      ∑ r ∈ Finset.univ.erase r0, (∑' qp : ℕ × ℕ, TP r qp ρ θ) := by
  intro x r0 E T1 T3 TP TP0
  have hn_pos : 0 < n := by omega
  have hparseval := fibre_parseval hn hsumm henergy hρ θ
  have hE1 : E ρ θ = ρ ^ (x - 1) * (∑ r : Fin n, ‖fibrePart n h r ρ θ‖ ^ 2 - 1) := by
    simp only [E, x]
    rw [← hparseval]
    ring
  rw [hE1, ← Finset.add_sum_erase Finset.univ (fun r => ‖fibrePart n h r ρ θ‖ ^ 2) (Finset.mem_univ r0)]
  have hsplit_fin :
      ρ ^ (x - 1) * (‖fibrePart n h r0 ρ θ‖ ^ 2 +
        ∑ r ∈ Finset.univ.erase r0, ‖fibrePart n h r ρ θ‖ ^ 2 - 1) =
      ρ ^ (x - 1) * (‖fibrePart n h r0 ρ θ‖ ^ 2 - 1) +
      ∑ r ∈ Finset.univ.erase r0, ρ ^ (x - 1) * ‖fibrePart n h r ρ θ‖ ^ 2 := by
    rw [← Finset.mul_sum]; ring
  rw [hsplit_fin]
  have hF0_summ : Summable (fun q : ℕ => cTerm n h ρ θ (q * n)) := by
    simpa only [Function.comp_def] using
      (summable_norm_cTerm hn hsumm henergy hρ θ).of_norm.comp_injective
        (fun a b hab => Nat.eq_of_mul_eq_mul_right hn_pos hab)
  have hF0_eq : fibrePart n h r0 ρ θ = 1 + ∑' q : ℕ, cTerm n h ρ θ ((q + 1) * n) := by
    simp only [fibrePart, r0, add_zero]
    rw [hF0_summ.tsum_eq_zero_add]
    have h0 : cTerm n h ρ θ (0 * n) = 1 := by simp [cTerm, aCoeff]
    rw [h0]
  have hnorm1 : ∀ z : ℂ, ‖(1 : ℂ) + z‖ ^ 2 - 1 = 2 * z.re + ‖z‖ ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add]
    ring
  have hS0_summ : Summable (fun q : ℕ => cTerm n h ρ θ ((q + 1) * n)) := by
    simpa only [Function.comp_def] using hF0_summ.comp_injective Nat.succ_injective
  have hS0_re : (∑' q : ℕ, cTerm n h ρ θ ((q + 1) * n)).re =
      (cTerm n h ρ θ n).re + ∑' q : ℕ, (cTerm n h ρ θ ((q + 2) * n)).re := by
    have hS0_summ2 : Summable (fun q : ℕ => cTerm n h ρ θ ((q + 2) * n)) := by
      simpa only [Function.comp_def] using hS0_summ.comp_injective Nat.succ_injective
    rw [hS0_summ.tsum_eq_zero_add, zero_add, one_mul, Complex.add_re]
    congr 1
    exact (hS0_summ2.hasSum.map Complex.reAddGroupHom Complex.continuous_re).tsum_eq.symm
  have hS0_sq : ‖∑' q : ℕ, cTerm n h ρ θ ((q + 1) * n)‖ ^ 2 =
      ∑' qp : ℕ × ℕ, (cTerm n h ρ θ ((qp.1 + 1) * n) * starRingEnd ℂ (cTerm n h ρ θ ((qp.2 + 1) * n))).re :=
    norm_sq_tsum_eq hn hsumm henergy hρ θ (fun q => (q + 1) * n)
      (fun a b hab => by
        have := Nat.eq_of_mul_eq_mul_right hn_pos hab
        omega)
  have hr0_eq : ρ ^ (x - 1) * (‖fibrePart n h r0 ρ θ‖ ^ 2 - 1) =
      T1 ρ θ + (∑' q : ℕ, T3 q ρ θ) + (∑' qp : ℕ × ℕ, TP0 qp ρ θ) := by
    rw [hF0_eq, hnorm1, hS0_re, hS0_sq]
    simp only [T1, T3, TP0, TP, r0, add_zero]
    rw [mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, mul_comm (ρ ^ (x - 1)) 2,
      tsum_mul_left, tsum_mul_left]
  rw [hr0_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  have hFr_sq : ‖fibrePart n h r ρ θ‖ ^ 2 =
      ∑' qp : ℕ × ℕ, (cTerm n h ρ θ (qp.1 * n + r.val) * starRingEnd ℂ (cTerm n h ρ θ (qp.2 * n + r.val))).re :=
    norm_sq_tsum_eq hn hsumm henergy hρ θ (fun q => q * n + r.val)
      (fun a b hab => Nat.eq_of_mul_eq_mul_right hn_pos (Nat.add_right_cancel hab))
  rw [hFr_sq, ← tsum_mul_left]

private lemma measurable_cTerm_comp (n : ℕ) (h : ℕ → ℂ) (m : ℕ) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun ρ : ℝ => cTerm n h ρ (g ρ) m) := by
  unfold cTerm; fun_prop

private noncomputable def h3E (n : ℕ) (h : ℕ → ℂ) (ρ θ : ℝ) : ℝ :=
  (ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
    ∑ ν : Fin n,
      ‖(1 : ℂ) + ∑' j : ℕ,
        h (j + 2) *
          ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
          Complex.exp (-Complex.I *
            ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
              (n : ℝ) : ℝ) : ℂ))‖ ^ 2 -
  ρ ^ (1 / (n : ℝ) - 1)

private noncomputable def h3T1 (n : ℕ) (h : ℕ → ℂ) (ρ θ : ℝ) : ℝ :=
  2 * ρ ^ (1 / (n : ℝ) - 1) * (cTerm n h ρ θ n).re

private noncomputable def h3T3 (n : ℕ) (h : ℕ → ℂ) (q : ℕ) (ρ θ : ℝ) : ℝ :=
  2 * ρ ^ (1 / (n : ℝ) - 1) * (cTerm n h ρ θ ((q + 2) * n)).re

private noncomputable def h3TP (n : ℕ) (h : ℕ → ℂ) (r : Fin n) (qp : ℕ × ℕ) (ρ θ : ℝ) : ℝ :=
  ρ ^ (1 / (n : ℝ) - 1) *
    (cTerm n h ρ θ (qp.1 * n + r.val) * starRingEnd ℂ (cTerm n h ρ θ (qp.2 * n + r.val))).re

private noncomputable def h3TP0 (n : ℕ) (h : ℕ → ℂ) (hn : 0 < n) (qp : ℕ × ℕ) (ρ θ : ℝ) : ℝ :=
  h3TP n h ⟨0, hn⟩ (qp.1 + 1, qp.2 + 1) ρ θ

private noncomputable def h3C_op (τ : ℝ) (F : ℝ → ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (F ρ (Real.arcsin (τ * ρ)) + F ρ (Real.pi - Real.arcsin (τ * ρ))) /
    Real.sqrt (1 - τ ^ 2 * ρ ^ 2)

private noncomputable def h3S_op (F : ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  F r 0 + F r Real.pi

private lemma h3_geom_nat {a : ℝ} (ha : 1 < a) : Summable (fun q : ℕ => a ^ (-(q : ℝ))) := by
  have hEq : (fun q : ℕ => a ^ (-(q : ℝ))) = (fun q : ℕ => a⁻¹ ^ q) := by
    ext q; rw [Real.rpow_neg (by linarith), Real.rpow_natCast, inv_pow]
  rw [hEq]
  exact summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ha)

private lemma h3_geom_prod {a : ℝ} (ha : 1 < a) :
    Summable (fun qp : ℕ × ℕ => a ^ (-((qp.1 : ℝ) + (qp.2 : ℝ)))) := by
  have hEq : (fun qp : ℕ × ℕ => a ^ (-((qp.1 : ℝ) + (qp.2 : ℝ)))) =
      (fun qp : ℕ × ℕ => a ^ (-(qp.1 : ℝ)) * a ^ (-(qp.2 : ℝ))) := by
    ext ⟨q, p⟩; rw [← Real.rpow_add (by linarith)]; congr 1; ring
  rw [hEq]
  exact (h3_geom_nat ha).mul_of_nonneg (h3_geom_nat ha) (fun _ => by positivity) (fun _ => by positivity)

private lemma h3_T3_le {n : ℕ} (hn : 10 ≤ n) {h : ℕ → ℂ}
    (hsumm : Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2))
    (henergy : (∑' j : ℕ, ‖h (j + 2)‖ ^ 2) ≤ (n : ℝ) / Real.pi)
    (q : ℕ) {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    |h3T3 n h q ρ θ| ≤
      (2 * Real.sqrt ((n : ℝ) / Real.pi)) * ρ ^ (1 / (n : ℝ) - 3 - (q : ℝ)) := by
  have hn_posR : (0 : ℝ) < n := by positivity
  have hH_le : ∀ m : ℕ, ‖aCoeff h m‖ ≤ Real.sqrt ((n : ℝ) / Real.pi) :=
    norm_aCoeff_le hn hsumm henergy
  simp only [h3T3, cTerm]
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ρ ^ (1 / (n : ℝ) - 1))]
  have hre : |(aCoeff h ((q + 2) * n) * ((ρ ^ (-((((q + 2) * n : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((((q + 2) * n : ℕ) : ℝ) * θ / (n : ℝ) : ℝ))).re| ≤
      Real.sqrt ((n : ℝ) / Real.pi) * ρ ^ (-((q : ℝ) + 2)) := by
    calc _ ≤ ‖aCoeff h ((q + 2) * n) * ((ρ ^ (-((((q + 2) * n : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((((q + 2) * n : ℕ) : ℝ) * θ / (n : ℝ) : ℝ))‖ :=
          Complex.abs_re_le_norm _
      _ = ‖aCoeff h ((q + 2) * n)‖ * ρ ^ (-((((q + 2) * n : ℕ) : ℝ) / (n : ℝ))) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by positivity)]
          have h1 : -Complex.I * ((((q + 2) * n : ℕ) : ℝ) * θ / (n : ℝ) : ℝ) =
              (((-((((q + 2) * n : ℕ) : ℝ) * θ / (n : ℝ)) : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [h1, Complex.norm_exp_ofReal_mul_I, mul_one]
      _ = ‖aCoeff h ((q + 2) * n)‖ * ρ ^ (-((q : ℝ) + 2)) := by
          congr 2; push_cast; field_simp [hn_posR.ne']
      _ ≤ Real.sqrt ((n : ℝ) / Real.pi) * ρ ^ (-((q : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_right (hH_le _) (by positivity)
  have hrpow : ρ ^ (1 / (n : ℝ) - 1) * ρ ^ (-((q : ℝ) + 2)) = ρ ^ (1 / (n : ℝ) - 3 - (q : ℝ)) := by
    rw [← Real.rpow_add hρ]; congr 1; ring
  calc 2 * ρ ^ (1 / (n : ℝ) - 1) * _ ≤
        2 * ρ ^ (1 / (n : ℝ) - 1) * (Real.sqrt ((n : ℝ) / Real.pi) * ρ ^ (-((q : ℝ) + 2))) :=
        mul_le_mul_of_nonneg_left hre (by positivity)
    _ = (2 * Real.sqrt ((n : ℝ) / Real.pi)) * (ρ ^ (1 / (n : ℝ) - 1) * ρ ^ (-((q : ℝ) + 2))) := by ring
    _ = (2 * Real.sqrt ((n : ℝ) / Real.pi)) * ρ ^ (1 / (n : ℝ) - 3 - (q : ℝ)) := by rw [hrpow]

private lemma h3_TP_le {n : ℕ} (hn : 10 ≤ n) {h : ℕ → ℂ}
    (hsumm : Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2))
    (henergy : (∑' j : ℕ, ‖h (j + 2)‖ ^ 2) ≤ (n : ℝ) / Real.pi)
    (r : Fin n) (qp : ℕ × ℕ) {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    |h3TP n h r qp ρ θ| ≤
      Real.sqrt ((n : ℝ) / Real.pi) ^ 2 *
        ρ ^ (-1 - (2 * (r.val : ℝ) - 1) / (n : ℝ)) * ρ ^ (-((qp.1 : ℝ) + (qp.2 : ℝ))) := by
  have hn_pos : 0 < n := by omega
  have hn_posR : (0 : ℝ) < n := by positivity
  have hH_le : ∀ m : ℕ, ‖aCoeff h m‖ ≤ Real.sqrt ((n : ℝ) / Real.pi) :=
    norm_aCoeff_le hn hsumm henergy
  have heq := pair_term_eq hn_pos h hρ θ r qp.1 qp.2
  simp only [h3TP]
  rw [heq, abs_mul, abs_of_nonneg (Real.rpow_nonneg hρ.le _)]
  have hre : |(aCoeff h (qp.1 * n + r.val) * starRingEnd ℂ (aCoeff h (qp.2 * n + r.val)) *
      Complex.exp (-Complex.I * ((((qp.1 : ℤ) - (qp.2 : ℤ) : ℤ) : ℝ) * θ : ℝ))).re| ≤
      Real.sqrt ((n : ℝ) / Real.pi) ^ 2 := by
    calc _ ≤ ‖aCoeff h (qp.1 * n + r.val) * starRingEnd ℂ (aCoeff h (qp.2 * n + r.val)) *
            Complex.exp (-Complex.I * ((((qp.1 : ℤ) - (qp.2 : ℤ) : ℤ) : ℝ) * θ : ℝ))‖ :=
          Complex.abs_re_le_norm _
      _ = ‖aCoeff h (qp.1 * n + r.val)‖ * ‖aCoeff h (qp.2 * n + r.val)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_conj]
          have h1 : -Complex.I * ((((qp.1 : ℤ) - (qp.2 : ℤ) : ℤ) : ℝ) * θ : ℝ) =
              (((-((((qp.1 : ℤ) - (qp.2 : ℤ) : ℤ) : ℝ) * θ) : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [h1, Complex.norm_exp_ofReal_mul_I, mul_one]
      _ ≤ Real.sqrt ((n : ℝ) / Real.pi) * Real.sqrt ((n : ℝ) / Real.pi) :=
          mul_le_mul (hH_le _) (hH_le _) (norm_nonneg _) (by positivity)
      _ = Real.sqrt ((n : ℝ) / Real.pi) ^ 2 := (sq _).symm
  have hrpow : ρ ^ (-1 - ((((qp.1 * n + r.val + (qp.2 * n + r.val) : ℕ) : ℝ) - 1) / (n : ℝ))) =
      ρ ^ (-1 - (2 * (r.val : ℝ) - 1) / (n : ℝ)) * ρ ^ (-((qp.1 : ℝ) + (qp.2 : ℝ))) := by
    rw [← Real.rpow_add hρ]
    congr 1; push_cast; field_simp [hn_posR.ne']; ring
  rw [hrpow, mul_assoc (Real.sqrt ((n : ℝ) / Real.pi) ^ 2)]
  exact mul_le_mul_of_nonneg_right hre (by positivity)

private lemma h3_T1_C_eq {n : ℕ} (hn : 10 ≤ n) {τ : ℝ} (hτ : 0 < τ) (h : ℕ → ℂ)
    {s : ℝ} (hs0 : 0 < s) :
    ∀ ρ ∈ Set.Ioo s τ⁻¹,
      h3C_op τ (h3T1 n h) ρ =
        4 * (h n).im * τ * (ρ ^ (1 / (n : ℝ) - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by
  intro ρ hρ
  have hn_posR : (0 : ℝ) < n := by positivity
  have hρ0 : 0 < ρ := hs0.trans hρ.1
  have hτρ_lt1 : τ * ρ < 1 := by
    calc τ * ρ < τ * τ⁻¹ := mul_lt_mul_of_pos_left hρ.2 hτ
      _ = 1 := mul_inv_cancel₀ hτ.ne'
  have hτρ_pos : 0 < τ * ρ := mul_pos hτ hρ0
  simp only [h3C_op, h3T1, cTerm]
  have ha_n : aCoeff h n = h n := by
    obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [hk]; rfl
  rw [ha_n]
  have hdiv_n : (n : ℝ) / (n : ℝ) = 1 := div_self hn_posR.ne'
  have hmul_n : ∀ θ : ℝ, (n : ℝ) * θ / (n : ℝ) = θ := fun θ => by field_simp [hn_posR.ne']
  simp_rw [hdiv_n, hmul_n]
  have hre_exp : ∀ θ : ℝ,
      (h n * ((ρ ^ (-(1 : ℝ)) : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ : ℂ))).re =
      ρ ^ (-(1 : ℝ)) * ((h n).re * Real.cos θ + (h n).im * Real.sin θ) := by
    intro θ
    have h1 : -Complex.I * (θ : ℂ) = (((-θ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [h1, mul_right_comm]
    simp only [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, Real.cos_neg, Real.sin_neg]
    ring
  rw [hre_exp (Real.arcsin (τ * ρ)), hre_exp (Real.pi - Real.arcsin (τ * ρ)),
    Real.cos_pi_sub, Real.sin_pi_sub, Real.sin_arcsin (by linarith) hτρ_lt1.le]
  have hrpow_cancel : ρ ^ (1 / (n : ℝ) - 1) * ρ ^ (-(1 : ℝ)) * (τ * ρ) =
      τ * ρ ^ (1 / (n : ℝ) - 1) := by
    have h1 : ρ ^ (-(1 : ℝ)) * ρ = 1 := by
      rw [Real.rpow_neg_one, inv_mul_cancel₀ hρ0.ne']
    calc ρ ^ (1 / (n : ℝ) - 1) * ρ ^ (-(1 : ℝ)) * (τ * ρ)
        = τ * ρ ^ (1 / (n : ℝ) - 1) * (ρ ^ (-(1 : ℝ)) * ρ) := by ring
      _ = τ * ρ ^ (1 / (n : ℝ) - 1) := by rw [h1, mul_one]
  calc (2 * ρ ^ (1 / (n : ℝ) - 1) * (ρ ^ (-(1 : ℝ)) * ((h n).re * Real.cos (Real.arcsin (τ * ρ)) + (h n).im * (τ * ρ))) +
        2 * ρ ^ (1 / (n : ℝ) - 1) * (ρ ^ (-(1 : ℝ)) * ((h n).re * -Real.cos (Real.arcsin (τ * ρ)) + (h n).im * (τ * ρ)))) /
        Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
      = (4 * (h n).im * (ρ ^ (1 / (n : ℝ) - 1) * ρ ^ (-(1 : ℝ)) * (τ * ρ))) /
          Real.sqrt (1 - τ ^ 2 * ρ ^ 2) := by ring
    _ = 4 * (h n).im * τ * (ρ ^ (1 / (n : ℝ) - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) := by
        rw [hrpow_cancel]; ring

private lemma h3_T1_S_eq {n : ℕ} (hn : 10 ≤ n) (h : ℕ → ℂ) :
    ∀ r ∈ Set.Ioi (3 : ℝ), h3S_op (h3T1 n h) r = 0 := by
  intro r _
  have hn_posR : (0 : ℝ) < n := by positivity
  simp only [h3S_op, h3T1, cTerm]
  have hmul_n : ∀ θ : ℝ, (n : ℝ) * θ / (n : ℝ) = θ := fun θ => by field_simp [hn_posR.ne']
  simp_rw [hmul_n]
  have h0 : Complex.exp (-Complex.I * ((0 : ℝ) : ℂ)) = 1 := by simp
  have hpi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
    have h1 : -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) := by ring
    rw [h1, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [h0, hpi]
  simp

private lemma h3_curved_integral_split {n : ℕ} (hn : 10 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    (hτ3 : 3 * τ ≤ 1 / 2) {h : ℕ → ℂ}
    (hsumm : Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2))
    (henergy : (∑' j : ℕ, ‖h (j + 2)‖ ^ 2) ≤ (n : ℝ) / Real.pi) :
    let s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
    let hn_pos : 0 < n := by omega
    let r0 : Fin n := ⟨0, hn_pos⟩
    Summable (fun q : ℕ => ∫ ρ in Set.Ioo s τ⁻¹, h3C_op τ (h3T3 n h q) ρ) ∧
    Summable (fun qp : ℕ × ℕ => ∫ ρ in Set.Ioo s τ⁻¹, h3C_op τ (h3TP0 n h hn_pos qp) ρ) ∧
    (∀ r ∈ Finset.univ.erase r0,
      Summable (fun qp : ℕ × ℕ => ∫ ρ in Set.Ioo s τ⁻¹, h3C_op τ (h3TP n h r qp) ρ)) ∧
    ∫ ρ in Set.Ioo s τ⁻¹, h3C_op τ (h3E n h) ρ =
      (∫ ρ in Set.Ioo s τ⁻¹, h3C_op τ (h3T1 n h) ρ) +
      (∑' q : ℕ, ∫ ρ in Set.Ioo s τ⁻¹, h3C_op τ (h3T3 n h q) ρ) +
      (∑' qp : ℕ × ℕ, ∫ ρ in Set.Ioo s τ⁻¹, h3C_op τ (h3TP0 n h hn_pos qp) ρ) +
      ∑ r ∈ Finset.univ.erase r0,
        (∑' qp : ℕ × ℕ, ∫ ρ in Set.Ioo s τ⁻¹, h3C_op τ (h3TP n h r qp) ρ) := by
  intro s hn_pos r0
  have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_posR : (0 : ℝ) < n := by positivity
  let x : ℝ := 1 / (n : ℝ)
  have hx1 : x ≤ 1 / 10 := by
    simp only [x]; rw [one_div_le_one_div hn_posR (by norm_num)]; exact hn'
  have hs0 : 0 < s := by positivity
  have hs_gt : (5 / 2 : ℝ) < s := by
    simp only [s]
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have hsq : (5 / 2 * Real.sqrt (1 + 9 * τ ^ 2)) ^ 2 < (3 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  have hs1 : 1 < s := by linarith
  have hs_lt3 : s < 3 := by
    simp only [s]
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have h1 : 1 < Real.sqrt (1 + 9 * τ ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; nlinarith
    linarith
  have h3_lt : (3 : ℝ) < τ⁻¹ := by rw [← one_div, lt_div_iff₀ hτ]; linarith
  have hs_lt : s < τ⁻¹ := hs_lt3.trans h3_lt
  let H : ℝ := Real.sqrt ((n : ℝ) / Real.pi)
  have hint_inv : IntegrableOn (fun ρ : ℝ => (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹) (Set.Ioo s τ⁻¹) :=
    integrableOn_inv_sqrt_one_sub_sq hτ hs0.le hs_lt
  have hT3_C := integral_tsum_of_bound (μ := volume.restrict (Set.Ioo s τ⁻¹))
    (f := fun q => h3C_op τ (h3T3 n h q))
    (c := fun q => 4 * H * s ^ (x - 3) * s ^ (-(q : ℝ)))
    (g := fun ρ => (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹)
    (fun q => by
      have hm1 := measurable_cTerm_comp n h ((q + 2) * n) (g := fun ρ => Real.arcsin (τ * ρ)) (by fun_prop)
      have hm2 := measurable_cTerm_comp n h ((q + 2) * n) (g := fun ρ => Real.pi - Real.arcsin (τ * ρ)) (by fun_prop)
      unfold h3C_op h3T3; fun_prop)
    (fun q => by positivity)
    ((h3_geom_nat hs1).mul_left _)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ _; positivity)
    hint_inv
    (fun q => by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
      have hρ0 : 0 < ρ := hs0.trans hρ.1
      simp only [h3C_op, Real.norm_eq_abs, div_eq_mul_inv, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h1 := h3_T3_le hn hsumm henergy q hρ0 (Real.arcsin (τ * ρ))
      have h2 := h3_T3_le hn hsumm henergy q hρ0 (Real.pi - Real.arcsin (τ * ρ))
      have hρ_le : ρ ^ (x - 3 - (q : ℝ)) ≤ s ^ (x - 3) * s ^ (-(q : ℝ)) := by
        rw [← Real.rpow_add hs0, show x - 3 + -(q : ℝ) = x - 3 - (q : ℝ) by ring]
        exact Real.rpow_le_rpow_of_nonpos hs0 hρ.1.le (by linarith)
      calc |h3T3 n h q ρ _ + h3T3 n h q ρ _| ≤ |h3T3 n h q ρ _| + |h3T3 n h q ρ _| := abs_add_le _ _
        _ ≤ 2 * H * ρ ^ (x - 3 - (q : ℝ)) + 2 * H * ρ ^ (x - 3 - (q : ℝ)) := add_le_add h1 h2
        _ = 4 * H * ρ ^ (x - 3 - (q : ℝ)) := by ring
        _ ≤ 4 * H * (s ^ (x - 3) * s ^ (-(q : ℝ))) := mul_le_mul_of_nonneg_left hρ_le (by positivity)
        _ = 4 * H * s ^ (x - 3) * s ^ (-(q : ℝ)) := by ring)
  have hTP0_C := integral_tsum_of_bound (μ := volume.restrict (Set.Ioo s τ⁻¹))
    (f := fun qp => h3C_op τ (h3TP0 n h hn_pos qp))
    (c := fun qp => 2 * H ^ 2 * s ^ (-1 + x - 2) * s ^ (-((qp.1 : ℝ) + (qp.2 : ℝ))))
    (g := fun ρ => (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹)
    (fun qp => by
      have hm1 := measurable_cTerm_comp n h ((qp.1 + 1) * n + r0.val) (g := fun ρ => Real.arcsin (τ * ρ)) (by fun_prop)
      have hm2 := measurable_cTerm_comp n h ((qp.2 + 1) * n + r0.val) (g := fun ρ => Real.arcsin (τ * ρ)) (by fun_prop)
      have hm3 := measurable_cTerm_comp n h ((qp.1 + 1) * n + r0.val) (g := fun ρ => Real.pi - Real.arcsin (τ * ρ)) (by fun_prop)
      have hm4 := measurable_cTerm_comp n h ((qp.2 + 1) * n + r0.val) (g := fun ρ => Real.pi - Real.arcsin (τ * ρ)) (by fun_prop)
      unfold h3C_op h3TP0 h3TP; fun_prop)
    (fun qp => by positivity)
    ((h3_geom_prod hs1).mul_left _)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ _; positivity)
    hint_inv
    (fun qp => by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
      have hρ0 : 0 < ρ := hs0.trans hρ.1
      simp only [h3C_op, Real.norm_eq_abs, div_eq_mul_inv, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h1 := h3_TP_le hn hsumm henergy r0 (qp.1 + 1, qp.2 + 1) hρ0 (Real.arcsin (τ * ρ))
      have h2 := h3_TP_le hn hsumm henergy r0 (qp.1 + 1, qp.2 + 1) hρ0 (Real.pi - Real.arcsin (τ * ρ))
      have hexp : ρ ^ (-1 - (2 * (r0.val : ℝ) - 1) / (n : ℝ)) * ρ ^ (-(((qp.1 + 1 : ℕ) : ℝ) + ((qp.2 + 1 : ℕ) : ℝ))) ≤
          s ^ (-1 + x - 2) * s ^ (-((qp.1 : ℝ) + (qp.2 : ℝ))) := by
        rw [← Real.rpow_add hρ0, ← Real.rpow_add hs0]
        have heq : -1 - (2 * (r0.val : ℝ) - 1) / (n : ℝ) + -(((qp.1 + 1 : ℕ) : ℝ) + ((qp.2 + 1 : ℕ) : ℝ)) =
            -1 + x - 2 + -((qp.1 : ℝ) + (qp.2 : ℝ)) := by
          simp only [r0, x]; push_cast; ring
        rw [heq]
        exact Real.rpow_le_rpow_of_nonpos hs0 hρ.1.le (by linarith [Nat.cast_nonneg (α := ℝ) qp.1, Nat.cast_nonneg (α := ℝ) qp.2])
      calc |h3TP0 n h hn_pos qp ρ _ + h3TP0 n h hn_pos qp ρ _|
            ≤ |h3TP0 n h hn_pos qp ρ _| + |h3TP0 n h hn_pos qp ρ _| := abs_add_le _ _
        _ ≤ _ + _ := add_le_add h1 h2
        _ = 2 * H ^ 2 * (ρ ^ (-1 - (2 * (r0.val : ℝ) - 1) / (n : ℝ)) * ρ ^ (-(((qp.1 + 1 : ℕ) : ℝ) + ((qp.2 + 1 : ℕ) : ℝ)))) := by ring
        _ ≤ 2 * H ^ 2 * (s ^ (-1 + x - 2) * s ^ (-((qp.1 : ℝ) + (qp.2 : ℝ)))) := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = 2 * H ^ 2 * s ^ (-1 + x - 2) * s ^ (-((qp.1 : ℝ) + (qp.2 : ℝ))) := by ring)
  have hTPr_C : ∀ r ∈ Finset.univ.erase r0,
      Integrable (fun ρ => ∑' qp : ℕ × ℕ, h3C_op τ (h3TP n h r qp) ρ) (volume.restrict (Set.Ioo s τ⁻¹)) ∧
      Summable (fun qp : ℕ × ℕ => ∫ ρ in Set.Ioo s τ⁻¹, h3C_op τ (h3TP n h r qp) ρ) ∧
      ∫ ρ in Set.Ioo s τ⁻¹, (∑' qp : ℕ × ℕ, h3C_op τ (h3TP n h r qp) ρ) =
        ∑' qp : ℕ × ℕ, ∫ ρ in Set.Ioo s τ⁻¹, h3C_op τ (h3TP n h r qp) ρ := by
    intro r hr
    have hr_pos : 1 ≤ r.val := by
      have : r ≠ r0 := (Finset.mem_erase.mp hr).1
      have : r.val ≠ 0 := fun h0 => this (Fin.ext h0)
      omega
    have hv_pos : 0 < (2 * (r.val : ℝ) - 1) / (n : ℝ) := by
      have hr1 : (1 : ℝ) ≤ r.val := by exact_mod_cast hr_pos
      have : (0 : ℝ) < 2 * (r.val : ℝ) - 1 := by linarith
      positivity
    exact integral_tsum_of_bound (μ := volume.restrict (Set.Ioo s τ⁻¹))
      (f := fun qp => h3C_op τ (h3TP n h r qp))
      (c := fun qp => 2 * H ^ 2 * s ^ (-1 - (2 * (r.val : ℝ) - 1) / (n : ℝ)) * s ^ (-((qp.1 : ℝ) + (qp.2 : ℝ))))
      (g := fun ρ => (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹)
      (fun qp => by
        have hm1 := measurable_cTerm_comp n h (qp.1 * n + r.val) (g := fun ρ => Real.arcsin (τ * ρ)) (by fun_prop)
        have hm2 := measurable_cTerm_comp n h (qp.2 * n + r.val) (g := fun ρ => Real.arcsin (τ * ρ)) (by fun_prop)
        have hm3 := measurable_cTerm_comp n h (qp.1 * n + r.val) (g := fun ρ => Real.pi - Real.arcsin (τ * ρ)) (by fun_prop)
        have hm4 := measurable_cTerm_comp n h (qp.2 * n + r.val) (g := fun ρ => Real.pi - Real.arcsin (τ * ρ)) (by fun_prop)
        unfold h3C_op h3TP; fun_prop)
      (fun qp => by positivity)
      ((h3_geom_prod hs1).mul_left _)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ _; positivity)
      hint_inv
      (fun qp => by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
        have hρ0 : 0 < ρ := hs0.trans hρ.1
        simp only [h3C_op, Real.norm_eq_abs, div_eq_mul_inv, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h1 := h3_TP_le hn hsumm henergy r qp hρ0 (Real.arcsin (τ * ρ))
        have h2 := h3_TP_le hn hsumm henergy r qp hρ0 (Real.pi - Real.arcsin (τ * ρ))
        have hexp : ρ ^ (-1 - (2 * (r.val : ℝ) - 1) / (n : ℝ)) * ρ ^ (-((qp.1 : ℝ) + (qp.2 : ℝ))) ≤
            s ^ (-1 - (2 * (r.val : ℝ) - 1) / (n : ℝ)) * s ^ (-((qp.1 : ℝ) + (qp.2 : ℝ))) := by
          rw [← Real.rpow_add hρ0, ← Real.rpow_add hs0]
          exact Real.rpow_le_rpow_of_nonpos hs0 hρ.1.le
            (by linarith [Nat.cast_nonneg (α := ℝ) qp.1, Nat.cast_nonneg (α := ℝ) qp.2])
        calc |h3TP n h r qp ρ _ + h3TP n h r qp ρ _|
              ≤ |h3TP n h r qp ρ _| + |h3TP n h r qp ρ _| := abs_add_le _ _
          _ ≤ _ + _ := add_le_add h1 h2
          _ = 2 * H ^ 2 * (ρ ^ (-1 - (2 * (r.val : ℝ) - 1) / (n : ℝ)) * ρ ^ (-((qp.1 : ℝ) + (qp.2 : ℝ)))) := by ring
          _ ≤ 2 * H ^ 2 * (s ^ (-1 - (2 * (r.val : ℝ) - 1) / (n : ℝ)) * s ^ (-((qp.1 : ℝ) + (qp.2 : ℝ)))) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = 2 * H ^ 2 * s ^ (-1 - (2 * (r.val : ℝ) - 1) / (n : ℝ)) * s ^ (-((qp.1 : ℝ) + (qp.2 : ℝ))) := by ring)
  have hT1_C_int : Integrable (h3C_op τ (h3T1 n h)) (volume.restrict (Set.Ioo s τ⁻¹)) := by
    have hmeas : Measurable (h3C_op τ (h3T1 n h)) := by
      have hm1 := measurable_cTerm_comp n h n (g := fun ρ => Real.arcsin (τ * ρ)) (by fun_prop)
      have hm2 := measurable_cTerm_comp n h n (g := fun ρ => Real.pi - Real.arcsin (τ * ρ)) (by fun_prop)
      unfold h3C_op h3T1; fun_prop
    refine (hint_inv.const_mul (|4 * (h n).im * τ| * s ^ (x - 1))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
    have hρ0 : 0 < ρ := hs0.trans hρ.1
    rw [h3_T1_C_eq hn hτ h hs0 ρ hρ, Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_nonneg (Real.rpow_nonneg hρ0.le _),
      abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv, mul_assoc]
    have hpow_le : ρ ^ (x - 1) ≤ s ^ (x - 1) :=
      Real.rpow_le_rpow_of_nonpos hs0 hρ.1.le (by linarith [hx1])
    have h4 : |4 * ((h n).im * τ)| = |4 * (h n).im * τ| := by congr 1; ring
    rw [h4]
    calc |4 * (h n).im * τ| * (ρ ^ (x - 1) * (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹)
        = |4 * (h n).im * τ| * ρ ^ (x - 1) * (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹ := by ring
      _ ≤ |4 * (h n).im * τ| * s ^ (x - 1) * (Real.sqrt (1 - τ ^ 2 * ρ ^ 2))⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _))
            (inv_nonneg.mpr (Real.sqrt_nonneg _))
  refine ⟨hT3_C.2.1, hTP0_C.2.1, fun r hr => (hTPr_C r hr).2.1, ?_⟩
  have hEq_C : Set.EqOn (h3C_op τ (h3E n h))
      (fun ρ => h3C_op τ (h3T1 n h) ρ + (∑' q : ℕ, h3C_op τ (h3T3 n h q) ρ) +
        (∑' qp : ℕ × ℕ, h3C_op τ (h3TP0 n h hn_pos qp) ρ) +
        ∑ r ∈ Finset.univ.erase r0, (∑' qp : ℕ × ℕ, h3C_op τ (h3TP n h r qp) ρ)) (Set.Ioo s τ⁻¹) := by
    intro ρ hρ
    have hρ1 : 1 < ρ := hs1.trans hρ.1
    have hρ0 : 0 < ρ := by linarith
    let θ1 := Real.arcsin (τ * ρ)
    let θ2 := Real.pi - Real.arcsin (τ * ρ)
    let d := Real.sqrt (1 - τ ^ 2 * ρ ^ 2)
    have hT3_s : ∀ θ : ℝ, Summable (fun q => h3T3 n h q ρ θ) := fun θ =>
      Summable.of_norm_bounded ((h3_geom_nat hρ1).mul_left (2 * Real.sqrt ((n : ℝ) / Real.pi) * ρ ^ (1 / (n : ℝ) - 3)))
        (fun q => by
          rw [Real.norm_eq_abs]
          exact (h3_T3_le hn hsumm henergy q hρ0 θ).trans_eq (by
            rw [show 1 / (n : ℝ) - 3 - (q : ℝ) = (1 / (n : ℝ) - 3) + -(q : ℝ) by ring,
              Real.rpow_add hρ0]; ring))
    have hTP_s : ∀ r : Fin n, ∀ θ : ℝ, Summable (fun qp : ℕ × ℕ => h3TP n h r qp ρ θ) := fun r θ =>
      Summable.of_norm_bounded ((h3_geom_prod hρ1).mul_left
        (Real.sqrt ((n : ℝ) / Real.pi) ^ 2 * ρ ^ (-1 - (2 * (r.val : ℝ) - 1) / (n : ℝ))))
        (fun qp => by rw [Real.norm_eq_abs]; exact h3_TP_le hn hsumm henergy r qp hρ0 θ)
    have hTP0_s : ∀ θ : ℝ, Summable (fun qp : ℕ × ℕ => h3TP0 n h hn_pos qp ρ θ) := fun θ =>
      Summable.comp_injective (i := fun qp : ℕ × ℕ => (qp.1 + 1, qp.2 + 1)) (hTP_s r0 θ)
        (fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega))
    change (h3E n h ρ θ1 + h3E n h ρ θ2) / d =
      (h3T1 n h ρ θ1 + h3T1 n h ρ θ2) / d +
      (∑' q : ℕ, (h3T3 n h q ρ θ1 + h3T3 n h q ρ θ2) / d) +
      (∑' qp : ℕ × ℕ, (h3TP0 n h hn_pos qp ρ θ1 + h3TP0 n h hn_pos qp ρ θ2) / d) +
      ∑ r ∈ Finset.univ.erase r0, (∑' qp : ℕ × ℕ, (h3TP n h r qp ρ θ1 + h3TP n h r qp ρ θ2) / d)
    have hE1 : h3E n h ρ θ1 =
        h3T1 n h ρ θ1 + (∑' q : ℕ, h3T3 n h q ρ θ1) +
        (∑' qp : ℕ × ℕ, h3TP0 n h hn_pos qp ρ θ1) +
        ∑ r ∈ Finset.univ.erase r0, (∑' qp : ℕ × ℕ, h3TP n h r qp ρ θ1) :=
      h3_e_decomp hn hsumm henergy hρ1 θ1
    have hE2 : h3E n h ρ θ2 =
        h3T1 n h ρ θ2 + (∑' q : ℕ, h3T3 n h q ρ θ2) +
        (∑' qp : ℕ × ℕ, h3TP0 n h hn_pos qp ρ θ2) +
        ∑ r ∈ Finset.univ.erase r0, (∑' qp : ℕ × ℕ, h3TP n h r qp ρ θ2) :=
      h3_e_decomp hn hsumm henergy hρ1 θ2
    have h1 : (∑' q : ℕ, (h3T3 n h q ρ θ1 + h3T3 n h q ρ θ2) / d) =
        ((∑' q : ℕ, h3T3 n h q ρ θ1) + (∑' q : ℕ, h3T3 n h q ρ θ2)) / d := by
      simp_rw [div_eq_mul_inv, tsum_mul_right, (hT3_s θ1).tsum_add (hT3_s θ2)]
    have h2 : (∑' qp : ℕ × ℕ, (h3TP0 n h hn_pos qp ρ θ1 + h3TP0 n h hn_pos qp ρ θ2) / d) =
        ((∑' qp : ℕ × ℕ, h3TP0 n h hn_pos qp ρ θ1) + (∑' qp : ℕ × ℕ, h3TP0 n h hn_pos qp ρ θ2)) / d := by
      simp_rw [div_eq_mul_inv, tsum_mul_right, (hTP0_s θ1).tsum_add (hTP0_s θ2)]
    have h3 : (∑ r ∈ Finset.univ.erase r0, ∑' qp : ℕ × ℕ, (h3TP n h r qp ρ θ1 + h3TP n h r qp ρ θ2) / d) =
        ((∑ r ∈ Finset.univ.erase r0, ∑' qp : ℕ × ℕ, h3TP n h r qp ρ θ1) +
         (∑ r ∈ Finset.univ.erase r0, ∑' qp : ℕ × ℕ, h3TP n h r qp ρ θ2)) / d := by
      have hterm : ∀ r : Fin n,
          (∑' qp : ℕ × ℕ, (h3TP n h r qp ρ θ1 + h3TP n h r qp ρ θ2) / d) =
            ((∑' qp : ℕ × ℕ, h3TP n h r qp ρ θ1) + (∑' qp : ℕ × ℕ, h3TP n h r qp ρ θ2)) * d⁻¹ := fun r => by
        simp_rw [div_eq_mul_inv, tsum_mul_right, (hTP_s r θ1).tsum_add (hTP_s r θ2)]
      simp_rw [hterm, ← Finset.sum_mul, Finset.sum_add_distrib, div_eq_mul_inv]
    rw [hE1, hE2, h1, h2, h3]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hEq_C]
  have hint_fin : Integrable (fun ρ => ∑ r ∈ Finset.univ.erase r0, (∑' qp : ℕ × ℕ, h3C_op τ (h3TP n h r qp) ρ))
      (volume.restrict (Set.Ioo s τ⁻¹)) :=
    integrable_finsetSum _ (fun r hr => (hTPr_C r hr).1)
  have hint12 : Integrable (fun ρ => h3C_op τ (h3T1 n h) ρ + ∑' q : ℕ, h3C_op τ (h3T3 n h q) ρ)
      (volume.restrict (Set.Ioo s τ⁻¹)) :=
    hT1_C_int.add hT3_C.1
  have hint123 : Integrable (fun ρ => h3C_op τ (h3T1 n h) ρ + (∑' q : ℕ, h3C_op τ (h3T3 n h q) ρ) +
      ∑' qp : ℕ × ℕ, h3C_op τ (h3TP0 n h hn_pos qp) ρ)
      (volume.restrict (Set.Ioo s τ⁻¹)) :=
    hint12.add hTP0_C.1
  rw [integral_add hint123 hint_fin,
    integral_add hint12 hTP0_C.1,
    integral_add hT1_C_int hT3_C.1,
    integral_finsetSum _ (fun r hr => (hTPr_C r hr).1),
    hT3_C.2.2, hTP0_C.2.2]
  congr 1
  exact Finset.sum_congr rfl (fun r hr => (hTPr_C r hr).2.2)

private lemma h3_straight_integral_split {n : ℕ} (hn : 10 ≤ n) {h : ℕ → ℂ}
    (hsumm : Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2))
    (henergy : (∑' j : ℕ, ‖h (j + 2)‖ ^ 2) ≤ (n : ℝ) / Real.pi) :
    let hn_pos : 0 < n := by omega
    let r0 : Fin n := ⟨0, hn_pos⟩
    Summable (fun q : ℕ => ∫ r in Set.Ioi (3 : ℝ), h3S_op (h3T3 n h q) r) ∧
    Summable (fun qp : ℕ × ℕ => ∫ r in Set.Ioi (3 : ℝ), h3S_op (h3TP0 n h hn_pos qp) r) ∧
    (∀ j ∈ Finset.univ.erase r0,
      Summable (fun qp : ℕ × ℕ => ∫ r in Set.Ioi (3 : ℝ), h3S_op (h3TP n h j qp) r)) ∧
    ∫ r in Set.Ioi (3 : ℝ), h3S_op (h3E n h) r =
      (∫ r in Set.Ioi (3 : ℝ), h3S_op (h3T1 n h) r) +
      (∑' q : ℕ, ∫ r in Set.Ioi (3 : ℝ), h3S_op (h3T3 n h q) r) +
      (∑' qp : ℕ × ℕ, ∫ r in Set.Ioi (3 : ℝ), h3S_op (h3TP0 n h hn_pos qp) r) +
      ∑ j ∈ Finset.univ.erase r0,
        (∑' qp : ℕ × ℕ, ∫ r in Set.Ioi (3 : ℝ), h3S_op (h3TP n h j qp) r) := by
  intro hn_pos r0
  have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_posR : (0 : ℝ) < n := by positivity
  let x : ℝ := 1 / (n : ℝ)
  have hx1 : x ≤ 1 / 10 := by
    simp only [x]; rw [one_div_le_one_div hn_posR (by norm_num)]; exact hn'
  let H : ℝ := Real.sqrt ((n : ℝ) / Real.pi)
  have hT3_S := integral_tsum_of_bound (μ := volume.restrict (Set.Ioi (3 : ℝ)))
    (f := fun q => h3S_op (h3T3 n h q))
    (c := fun q => 4 * H * (3 : ℝ) ^ (-(q : ℝ)))
    (g := fun r => r ^ (x - 3))
    (fun q => by
      have hm1 := measurable_cTerm_comp n h ((q + 2) * n) (g := fun _ => (0 : ℝ)) measurable_const
      have hm2 := measurable_cTerm_comp n h ((q + 2) * n) (g := fun _ => Real.pi) measurable_const
      unfold h3S_op h3T3; fun_prop)
    (fun q => by positivity)
    ((h3_geom_nat (by norm_num : (1 : ℝ) < 3)).mul_left _)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr0 : 0 < r := by linarith [Set.mem_Ioi.mp hr]
        positivity)
    (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num : (0 : ℝ) < 3))
    (fun q => by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr3 : 3 < r := Set.mem_Ioi.mp hr
      have hr0 : 0 < r := by linarith
      simp only [h3S_op, Real.norm_eq_abs]
      have h1 := h3_T3_le hn hsumm henergy q hr0 0
      have h2 := h3_T3_le hn hsumm henergy q hr0 Real.pi
      have hr_le : r ^ (x - 3 - (q : ℝ)) ≤ (3 : ℝ) ^ (-(q : ℝ)) * r ^ (x - 3) := by
        rw [show x - 3 - (q : ℝ) = (x - 3) + -(q : ℝ) by ring, Real.rpow_add hr0, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by norm_num) hr3.le (by linarith [Nat.cast_nonneg (α := ℝ) q]))
          (by positivity)
      calc |h3T3 n h q r 0 + h3T3 n h q r Real.pi| ≤ |h3T3 n h q r 0| + |h3T3 n h q r Real.pi| := abs_add_le _ _
        _ ≤ 2 * H * r ^ (x - 3 - (q : ℝ)) + 2 * H * r ^ (x - 3 - (q : ℝ)) := add_le_add h1 h2
        _ = 4 * H * r ^ (x - 3 - (q : ℝ)) := by ring
        _ ≤ 4 * H * ((3 : ℝ) ^ (-(q : ℝ)) * r ^ (x - 3)) := mul_le_mul_of_nonneg_left hr_le (by positivity)
        _ = 4 * H * (3 : ℝ) ^ (-(q : ℝ)) * r ^ (x - 3) := by ring)
  have hTP0_S := integral_tsum_of_bound (μ := volume.restrict (Set.Ioi (3 : ℝ)))
    (f := fun qp => h3S_op (h3TP0 n h hn_pos qp))
    (c := fun qp => 2 * H ^ 2 * (3 : ℝ) ^ (-((qp.1 : ℝ) + (qp.2 : ℝ))))
    (g := fun r => r ^ (-1 + x - 2))
    (fun qp => by
      have hm1 := measurable_cTerm_comp n h ((qp.1 + 1) * n + r0.val) (g := fun _ => (0 : ℝ)) measurable_const
      have hm2 := measurable_cTerm_comp n h ((qp.2 + 1) * n + r0.val) (g := fun _ => (0 : ℝ)) measurable_const
      have hm3 := measurable_cTerm_comp n h ((qp.1 + 1) * n + r0.val) (g := fun _ => Real.pi) measurable_const
      have hm4 := measurable_cTerm_comp n h ((qp.2 + 1) * n + r0.val) (g := fun _ => Real.pi) measurable_const
      unfold h3S_op h3TP0 h3TP; fun_prop)
    (fun qp => by positivity)
    ((h3_geom_prod (by norm_num : (1 : ℝ) < 3)).mul_left _)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        have hr0 : 0 < r := by linarith [Set.mem_Ioi.mp hr]
        positivity)
    (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num : (0 : ℝ) < 3))
    (fun qp => by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr3 : 3 < r := Set.mem_Ioi.mp hr
      have hr0 : 0 < r := by linarith
      simp only [h3S_op, Real.norm_eq_abs]
      have h1 := h3_TP_le hn hsumm henergy r0 (qp.1 + 1, qp.2 + 1) hr0 0
      have h2 := h3_TP_le hn hsumm henergy r0 (qp.1 + 1, qp.2 + 1) hr0 Real.pi
      have hexp : r ^ (-1 - (2 * (r0.val : ℝ) - 1) / (n : ℝ)) * r ^ (-(((qp.1 + 1 : ℕ) : ℝ) + ((qp.2 + 1 : ℕ) : ℝ))) ≤
          (3 : ℝ) ^ (-((qp.1 : ℝ) + (qp.2 : ℝ))) * r ^ (-1 + x - 2) := by
        rw [← Real.rpow_add hr0]
        have heq : -1 - (2 * (r0.val : ℝ) - 1) / (n : ℝ) + -(((qp.1 + 1 : ℕ) : ℝ) + ((qp.2 + 1 : ℕ) : ℝ)) =
            (-1 + x - 2) + -((qp.1 : ℝ) + (qp.2 : ℝ)) := by
          simp only [r0, x]; push_cast; ring
        rw [heq, Real.rpow_add hr0, mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (by norm_num) hr3.le
            (by linarith [Nat.cast_nonneg (α := ℝ) qp.1, Nat.cast_nonneg (α := ℝ) qp.2]))
          (by positivity)
      calc |h3TP0 n h hn_pos qp r 0 + h3TP0 n h hn_pos qp r Real.pi|
            ≤ |h3TP0 n h hn_pos qp r 0| + |h3TP0 n h hn_pos qp r Real.pi| := abs_add_le _ _
        _ ≤ _ + _ := add_le_add h1 h2
        _ = 2 * H ^ 2 * (r ^ (-1 - (2 * (r0.val : ℝ) - 1) / (n : ℝ)) * r ^ (-(((qp.1 + 1 : ℕ) : ℝ) + ((qp.2 + 1 : ℕ) : ℝ)))) := by ring
        _ ≤ 2 * H ^ 2 * ((3 : ℝ) ^ (-((qp.1 : ℝ) + (qp.2 : ℝ))) * r ^ (-1 + x - 2)) := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = 2 * H ^ 2 * (3 : ℝ) ^ (-((qp.1 : ℝ) + (qp.2 : ℝ))) * r ^ (-1 + x - 2) := by ring)
  have hTPr_S : ∀ r ∈ Finset.univ.erase r0,
      Integrable (fun ρ => ∑' qp : ℕ × ℕ, h3S_op (h3TP n h r qp) ρ) (volume.restrict (Set.Ioi (3 : ℝ))) ∧
      Summable (fun qp : ℕ × ℕ => ∫ ρ in Set.Ioi (3 : ℝ), h3S_op (h3TP n h r qp) ρ) ∧
      ∫ ρ in Set.Ioi (3 : ℝ), (∑' qp : ℕ × ℕ, h3S_op (h3TP n h r qp) ρ) =
        ∑' qp : ℕ × ℕ, ∫ ρ in Set.Ioi (3 : ℝ), h3S_op (h3TP n h r qp) ρ := by
    intro r hr
    have hr_pos : 1 ≤ r.val := by
      have : r ≠ r0 := (Finset.mem_erase.mp hr).1
      have : r.val ≠ 0 := fun h0 => this (Fin.ext h0)
      omega
    have hv_pos : 0 < (2 * (r.val : ℝ) - 1) / (n : ℝ) := by
      have hr1 : (1 : ℝ) ≤ r.val := by exact_mod_cast hr_pos
      have : (0 : ℝ) < 2 * (r.val : ℝ) - 1 := by linarith
      positivity
    exact integral_tsum_of_bound (μ := volume.restrict (Set.Ioi (3 : ℝ)))
      (f := fun qp => h3S_op (h3TP n h r qp))
      (c := fun qp => 2 * H ^ 2 * (3 : ℝ) ^ (-((qp.1 : ℝ) + (qp.2 : ℝ))))
      (g := fun ρ => ρ ^ (-1 - (2 * (r.val : ℝ) - 1) / (n : ℝ)))
      (fun qp => by
        have hm1 := measurable_cTerm_comp n h (qp.1 * n + r.val) (g := fun _ => (0 : ℝ)) measurable_const
        have hm2 := measurable_cTerm_comp n h (qp.2 * n + r.val) (g := fun _ => (0 : ℝ)) measurable_const
        have hm3 := measurable_cTerm_comp n h (qp.1 * n + r.val) (g := fun _ => Real.pi) measurable_const
        have hm4 := measurable_cTerm_comp n h (qp.2 * n + r.val) (g := fun _ => Real.pi) measurable_const
        unfold h3S_op h3TP; fun_prop)
      (fun qp => by positivity)
      ((h3_geom_prod (by norm_num : (1 : ℝ) < 3)).mul_left _)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
          have hρ0 : 0 < ρ := by linarith [Set.mem_Ioi.mp hρ]
          positivity)
      (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num : (0 : ℝ) < 3))
      (fun qp => by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
        have hρ3 : 3 < ρ := Set.mem_Ioi.mp hρ
        have hρ0 : 0 < ρ := by linarith
        simp only [h3S_op, Real.norm_eq_abs]
        have h1 := h3_TP_le hn hsumm henergy r qp hρ0 0
        have h2 := h3_TP_le hn hsumm henergy r qp hρ0 Real.pi
        have hexp : ρ ^ (-1 - (2 * (r.val : ℝ) - 1) / (n : ℝ)) * ρ ^ (-((qp.1 : ℝ) + (qp.2 : ℝ))) ≤
            (3 : ℝ) ^ (-((qp.1 : ℝ) + (qp.2 : ℝ))) * ρ ^ (-1 - (2 * (r.val : ℝ) - 1) / (n : ℝ)) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos (by norm_num) hρ3.le
              (by linarith [Nat.cast_nonneg (α := ℝ) qp.1, Nat.cast_nonneg (α := ℝ) qp.2]))
            (by positivity)
        calc |h3TP n h r qp ρ 0 + h3TP n h r qp ρ Real.pi|
              ≤ |h3TP n h r qp ρ 0| + |h3TP n h r qp ρ Real.pi| := abs_add_le _ _
          _ ≤ _ + _ := add_le_add h1 h2
          _ = 2 * H ^ 2 * (ρ ^ (-1 - (2 * (r.val : ℝ) - 1) / (n : ℝ)) * ρ ^ (-((qp.1 : ℝ) + (qp.2 : ℝ)))) := by ring
          _ ≤ 2 * H ^ 2 * ((3 : ℝ) ^ (-((qp.1 : ℝ) + (qp.2 : ℝ))) * ρ ^ (-1 - (2 * (r.val : ℝ) - 1) / (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = 2 * H ^ 2 * (3 : ℝ) ^ (-((qp.1 : ℝ) + (qp.2 : ℝ))) * ρ ^ (-1 - (2 * (r.val : ℝ) - 1) / (n : ℝ)) := by ring)
  have hT1_S_int : Integrable (h3S_op (h3T1 n h)) (volume.restrict (Set.Ioi (3 : ℝ))) := by
    rw [integrable_congr (ae_restrict_of_forall_mem measurableSet_Ioi (h3_T1_S_eq hn h))]
    exact integrable_zero _ _ _
  refine ⟨hT3_S.2.1, hTP0_S.2.1, fun j hj => (hTPr_S j hj).2.1, ?_⟩
  have hEq_S : Set.EqOn (h3S_op (h3E n h))
      (fun r => h3S_op (h3T1 n h) r + (∑' q : ℕ, h3S_op (h3T3 n h q) r) +
        (∑' qp : ℕ × ℕ, h3S_op (h3TP0 n h hn_pos qp) r) +
        ∑ j ∈ Finset.univ.erase r0, (∑' qp : ℕ × ℕ, h3S_op (h3TP n h j qp) r)) (Set.Ioi (3 : ℝ)) := by
    intro r hr
    have hr1 : 1 < r := by linarith [Set.mem_Ioi.mp hr]
    have hr0 : 0 < r := by linarith
    have hT3_s : ∀ θ : ℝ, Summable (fun q => h3T3 n h q r θ) := fun θ =>
      Summable.of_norm_bounded ((h3_geom_nat hr1).mul_left (2 * Real.sqrt ((n : ℝ) / Real.pi) * r ^ (1 / (n : ℝ) - 3)))
        (fun q => by
          rw [Real.norm_eq_abs]
          exact (h3_T3_le hn hsumm henergy q hr0 θ).trans_eq (by
            rw [show 1 / (n : ℝ) - 3 - (q : ℝ) = (1 / (n : ℝ) - 3) + -(q : ℝ) by ring,
              Real.rpow_add hr0]; ring))
    have hTP_s : ∀ j : Fin n, ∀ θ : ℝ, Summable (fun qp : ℕ × ℕ => h3TP n h j qp r θ) := fun j θ =>
      Summable.of_norm_bounded ((h3_geom_prod hr1).mul_left
        (Real.sqrt ((n : ℝ) / Real.pi) ^ 2 * r ^ (-1 - (2 * (j.val : ℝ) - 1) / (n : ℝ))))
        (fun qp => by rw [Real.norm_eq_abs]; exact h3_TP_le hn hsumm henergy j qp hr0 θ)
    have hTP0_s : ∀ θ : ℝ, Summable (fun qp : ℕ × ℕ => h3TP0 n h hn_pos qp r θ) := fun θ =>
      Summable.comp_injective (i := fun qp : ℕ × ℕ => (qp.1 + 1, qp.2 + 1)) (hTP_s r0 θ)
        (fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega))
    change h3E n h r 0 + h3E n h r Real.pi =
      (h3T1 n h r 0 + h3T1 n h r Real.pi) +
      (∑' q : ℕ, (h3T3 n h q r 0 + h3T3 n h q r Real.pi)) +
      (∑' qp : ℕ × ℕ, (h3TP0 n h hn_pos qp r 0 + h3TP0 n h hn_pos qp r Real.pi)) +
      ∑ j ∈ Finset.univ.erase r0, (∑' qp : ℕ × ℕ, (h3TP n h j qp r 0 + h3TP n h j qp r Real.pi))
    have hE1 : h3E n h r 0 =
        h3T1 n h r 0 + (∑' q : ℕ, h3T3 n h q r 0) +
        (∑' qp : ℕ × ℕ, h3TP0 n h hn_pos qp r 0) +
        ∑ j ∈ Finset.univ.erase r0, (∑' qp : ℕ × ℕ, h3TP n h j qp r 0) :=
      h3_e_decomp hn hsumm henergy hr1 0
    have hE2 : h3E n h r Real.pi =
        h3T1 n h r Real.pi + (∑' q : ℕ, h3T3 n h q r Real.pi) +
        (∑' qp : ℕ × ℕ, h3TP0 n h hn_pos qp r Real.pi) +
        ∑ j ∈ Finset.univ.erase r0, (∑' qp : ℕ × ℕ, h3TP n h j qp r Real.pi) :=
      h3_e_decomp hn hsumm henergy hr1 Real.pi
    have h1 : (∑' q : ℕ, (h3T3 n h q r 0 + h3T3 n h q r Real.pi)) =
        (∑' q : ℕ, h3T3 n h q r 0) + (∑' q : ℕ, h3T3 n h q r Real.pi) :=
      (hT3_s 0).tsum_add (hT3_s Real.pi)
    have h2 : (∑' qp : ℕ × ℕ, (h3TP0 n h hn_pos qp r 0 + h3TP0 n h hn_pos qp r Real.pi)) =
        (∑' qp : ℕ × ℕ, h3TP0 n h hn_pos qp r 0) + (∑' qp : ℕ × ℕ, h3TP0 n h hn_pos qp r Real.pi) :=
      (hTP0_s 0).tsum_add (hTP0_s Real.pi)
    have h3 : (∑ j ∈ Finset.univ.erase r0, ∑' qp : ℕ × ℕ, (h3TP n h j qp r 0 + h3TP n h j qp r Real.pi)) =
        (∑ j ∈ Finset.univ.erase r0, ∑' qp : ℕ × ℕ, h3TP n h j qp r 0) +
        (∑ j ∈ Finset.univ.erase r0, ∑' qp : ℕ × ℕ, h3TP n h j qp r Real.pi) := by
      simp_rw [(hTP_s _ 0).tsum_add (hTP_s _ Real.pi), Finset.sum_add_distrib]
    rw [hE1, hE2, h1, h2, h3]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hEq_S]
  have hint_fin : Integrable (fun r => ∑ j ∈ Finset.univ.erase r0, (∑' qp : ℕ × ℕ, h3S_op (h3TP n h j qp) r))
      (volume.restrict (Set.Ioi (3 : ℝ))) :=
    integrable_finsetSum _ (fun j hj => (hTPr_S j hj).1)
  have hint12 : Integrable (fun r => h3S_op (h3T1 n h) r + ∑' q : ℕ, h3S_op (h3T3 n h q) r)
      (volume.restrict (Set.Ioi (3 : ℝ))) :=
    hT1_S_int.add hT3_S.1
  have hint123 : Integrable (fun r => h3S_op (h3T1 n h) r + (∑' q : ℕ, h3S_op (h3T3 n h q) r) +
      ∑' qp : ℕ × ℕ, h3S_op (h3TP0 n h hn_pos qp) r)
      (volume.restrict (Set.Ioi (3 : ℝ))) :=
    hint12.add hTP0_S.1
  rw [integral_add hint123 hint_fin,
    integral_add hint12 hTP0_S.1,
    integral_add hT1_S_int hT3_S.1,
    integral_finsetSum _ (fun j hj => (hTPr_S j hj).1),
    hT3_S.2.2, hTP0_S.2.2]
  congr 1
  exact Finset.sum_congr rfl (fun j hj => (hTPr_S j hj).2.2)

private lemma h3_b1_bound {n : ℕ} (hn : 10 ≤ n) {τ : ℝ} (hτ : 0 < τ)
    {h : ℕ → ℂ} (hsumm : Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2))
    (henergy : (∑' j : ℕ, ‖h (j + 2)‖ ^ 2) ≤ (n : ℝ) / Real.pi) :
    let s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
    (∫ ρ in Set.Ioo s τ⁻¹, h3C_op τ (h3T1 n h) ρ) -
    (∫ r in Set.Ioi (3 : ℝ), h3S_op (h3T1 n h) r) ≤
      8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - 1 / (n : ℝ)) := by
  intro s
  have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_posR : (0 : ℝ) < n := by positivity
  let x : ℝ := 1 / (n : ℝ)
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 10 := by
    simp only [x]; rw [one_div_le_one_div hn_posR (by norm_num)]; exact hn'
  have hs0 : 0 < s := by positivity
  let H : ℝ := Real.sqrt ((n : ℝ) / Real.pi)
  have hH_le : ∀ m : ℕ, ‖aCoeff h m‖ ≤ H := norm_aCoeff_le hn hsumm henergy
  rw [setIntegral_congr_fun measurableSet_Ioi (h3_T1_S_eq hn h), integral_zero, sub_zero,
    setIntegral_congr_fun measurableSet_Ioo (h3_T1_C_eq hn hτ h hs0), integral_const_mul]
  have hint_nonneg : 0 ≤ ∫ ρ in Set.Ioo s τ⁻¹, ρ ^ (x - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2) :=
    setIntegral_nonneg measurableSet_Ioo (fun ρ hρ => by
      have hρ0 : 0 < ρ := hs0.trans hρ.1; positivity)
  have hfirst := curved_first_term_bound hτ hx0 (by linarith)
  have him_le : (h n).im ≤ H := by
    have ha_n : aCoeff h n = h n := by
      obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      rw [hk]; rfl
    calc (h n).im ≤ |(h n).im| := le_abs_self _
      _ ≤ ‖h n‖ := Complex.abs_im_le_norm _
      _ = ‖aCoeff h n‖ := by rw [ha_n]
      _ ≤ H := hH_le n
  have hstep1 : 4 * (h n).im * τ * (∫ ρ in Set.Ioo s τ⁻¹, ρ ^ (x - 1) / Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) ≤
      4 * H * (2 * (n : ℝ) + 4) * τ ^ (1 - 1 / (n : ℝ)) := by
    have hτ_pow : τ * τ ^ (-x) = τ ^ (1 - 1 / (n : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one τ]
      rw [← Real.rpow_add hτ, sub_eq_add_neg]
    have h2x : 2 / x + 4 = 2 * (n : ℝ) + 4 := by simp only [x]; field_simp [hn_posR.ne']
    calc 4 * (h n).im * τ * _ ≤ 4 * H * τ * _ := by
          have : 4 * (h n).im * τ ≤ 4 * H * τ := by nlinarith
          exact mul_le_mul_of_nonneg_right this hint_nonneg
      _ ≤ 4 * H * τ * ((2 / x + 4) * τ ^ (-x)) :=
          mul_le_mul_of_nonneg_left hfirst (by positivity)
      _ = 4 * H * (2 * (n : ℝ) + 4) * (τ * τ ^ (-x)) := by rw [h2x]; ring
      _ = 4 * H * (2 * (n : ℝ) + 4) * τ ^ (1 - 1 / (n : ℝ)) := by rw [hτ_pow]
  have hconst : 4 * H * (2 * (n : ℝ) + 4) ≤ 8 * (n : ℝ) ^ ((3 : ℝ) / 2) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) / Real.pi)]
    have hn3 : ((n : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (n : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hn_posR.le]
      norm_num
    rw [hn3]
    have hpi3 : (n : ℝ) / Real.pi ≤ (n : ℝ) / 3 :=
      div_le_div_of_nonneg_left hn_posR.le (by norm_num) Real.pi_gt_three.le
    have hsq_le : 16 * ((n : ℝ) / 3) * (2 * (n : ℝ) + 4) ^ 2 ≤ 64 * (n : ℝ) ^ 3 := by
      nlinarith [sq_nonneg (n : ℝ)]
    have h1 : 4 ^ 2 * ((n : ℝ) / Real.pi) * (2 * (n : ℝ) + 4) ^ 2 ≤
        16 * ((n : ℝ) / 3) * (2 * (n : ℝ) + 4) ^ 2 := by
      have : (4 : ℝ) ^ 2 * ((n : ℝ) / Real.pi) ≤ 16 * ((n : ℝ) / 3) := by linarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    linarith
  exact hstep1.trans (mul_le_mul_of_nonneg_right hconst (by positivity))

private lemma h3_s_pow_le {n : ℕ} (hn : 10 ≤ n) {τ : ℝ} (hτ : 0 < τ) :
    (3 / Real.sqrt (1 + 9 * τ ^ 2)) ^ (1 + 1 / (n : ℝ)) ≤ 4 := by
  have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_posR : (0 : ℝ) < n := by positivity
  have hx1 : 1 / (n : ℝ) ≤ 1 / 10 := by
    rw [one_div_le_one_div hn_posR (by norm_num)]; exact hn'
  have hs0 : 0 < 3 / Real.sqrt (1 + 9 * τ ^ 2) := by positivity
  have hs_lt3 : 3 / Real.sqrt (1 + 9 * τ ^ 2) < 3 := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    have h1 : 1 < Real.sqrt (1 + 9 * τ ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; nlinarith
    linarith
  have h3pow : (3 : ℝ) ^ (1 / 6 : ℝ) ≤ 4 / 3 := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) (by norm_num) ?_
    rw [← Real.rpow_natCast ((3 : ℝ) ^ (1 / 6 : ℝ)) 6, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc (3 / Real.sqrt (1 + 9 * τ ^ 2)) ^ (1 + 1 / (n : ℝ))
      ≤ 3 ^ (1 + 1 / (n : ℝ)) := Real.rpow_le_rpow hs0.le hs_lt3.le (by positivity)
    _ ≤ 3 ^ (1 + 1 / 6 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 3 * 3 ^ (1 / 6 : ℝ) := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
    _ ≤ 3 * (4 / 3) := mul_le_mul_of_nonneg_left h3pow (by norm_num)
    _ = 4 := by norm_num

private lemma h3_b3_bound {n : ℕ} (hn : 10 ≤ n) {τ : ℝ} (hτ : 0 < τ) (hτ3 : 3 * τ ≤ 1 / 2)
    {h : ℕ → ℂ} (hsumm : Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2))
    (henergy : (∑' j : ℕ, ‖h (j + 2)‖ ^ 2) ≤ (n : ℝ) / Real.pi)
    (hT3_C : Summable (fun q : ℕ => ∫ ρ in Set.Ioo (3 / Real.sqrt (1 + 9 * τ ^ 2)) τ⁻¹, h3C_op τ (h3T3 n h q) ρ))
    (hT3_S : Summable (fun q : ℕ => ∫ r in Set.Ioi (3 : ℝ), h3S_op (h3T3 n h q) r)) :
    (∑' q : ℕ, ∫ ρ in Set.Ioo (3 / Real.sqrt (1 + 9 * τ ^ 2)) τ⁻¹, h3C_op τ (h3T3 n h q) ρ) -
    (∑' q : ℕ, ∫ r in Set.Ioi (3 : ℝ), h3S_op (h3T3 n h q) r) ≤ 64 * (n : ℝ) * τ := by
  let s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
  let x : ℝ := 1 / (n : ℝ)
  let H : ℝ := Real.sqrt ((n : ℝ) / Real.pi)
  have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_posR : (0 : ℝ) < n := by positivity
  have hs_pow : s ^ (1 + x) ≤ 4 := h3_s_pow_le hn hτ
  rw [← hT3_C.tsum_sub hT3_S]
  have hrhs_summ : Summable (fun q : ℕ => 4 * H * τ * s ^ (1 + x) * (5 * ((q : ℝ) + 2) * (2 / 5 : ℝ) ^ (q + 2))) := by
    have hEq : ∀ q : ℕ, 5 * ((q : ℝ) + 2) * (2 / 5 : ℝ) ^ (q + 2) =
        2 * (((q : ℝ) + 2) * (2 / 5 : ℝ) ^ (q + 1)) := by
      intro q; rw [show q + 2 = (q + 1) + 1 by ring, pow_succ]; ring
    simp_rw [hEq]
    exact ((tsum_linear_two_fifths.1.mul_left 2).mul_left _)
  have hsum_le := (hT3_C.sub hT3_S).tsum_le_tsum
    (fun q => h3_b3_term_bound hn hτ hτ3 hsumm henergy q) hrhs_summ
  have hrhs_eval : ∑' q : ℕ, 4 * H * τ * s ^ (1 + x) * (5 * ((q : ℝ) + 2) * (2 / 5 : ℝ) ^ (q + 2)) =
      4 * H * τ * s ^ (1 + x) * (32 / 9) := by
    rw [tsum_mul_left]
    have hEq : (fun q : ℕ => 5 * ((q : ℝ) + 2) * (2 / 5 : ℝ) ^ (q + 2)) =
        (fun q : ℕ => 2 * (((q : ℝ) + 2) * (2 / 5 : ℝ) ^ (q + 1))) := by
      ext q; rw [show q + 2 = (q + 1) + 1 by ring, pow_succ]; ring
    rw [hEq, tsum_mul_left, tsum_linear_two_fifths.2]
    ring
  have hH_le_n : H ≤ (n : ℝ) := by
    simp only [H]
    rw [Real.sqrt_le_left hn_posR.le]
    have : (n : ℝ) / Real.pi ≤ (n : ℝ) := div_le_self hn_posR.le (by linarith [Real.pi_gt_three])
    nlinarith
  calc _ ≤ 4 * H * τ * s ^ (1 + x) * (32 / 9) := hsum_le.trans_eq hrhs_eval
    _ ≤ 4 * (n : ℝ) * τ * 4 * 4 := by
        have h1 : 4 * H * τ ≤ 4 * (n : ℝ) * τ := by nlinarith
        have h2 : s ^ (1 + x) * (32 / 9) ≤ 4 * 4 := by nlinarith [hs_pow]
        calc 4 * H * τ * s ^ (1 + x) * (32 / 9)
            = (4 * H * τ) * (s ^ (1 + x) * (32 / 9)) := by ring
          _ ≤ (4 * (n : ℝ) * τ) * (4 * 4) := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = 4 * (n : ℝ) * τ * 4 * 4 := by ring
    _ = 64 * (n : ℝ) * τ := by ring

private lemma h3_b4_bound {n : ℕ} (hn : 10 ≤ n) {τ : ℝ} (hτ : 0 < τ) (hτ3 : 3 * τ ≤ 1 / 2)
    {h : ℕ → ℂ} (hsumm : Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2))
    (henergy : (∑' j : ℕ, ‖h (j + 2)‖ ^ 2) ≤ (n : ℝ) / Real.pi)
    (hTP0_C : Summable (fun qp : ℕ × ℕ =>
      ∫ ρ in Set.Ioo (3 / Real.sqrt (1 + 9 * τ ^ 2)) τ⁻¹, h3C_op τ (h3TP0 n h (by omega) qp) ρ))
    (hTP0_S : Summable (fun qp : ℕ × ℕ =>
      ∫ r in Set.Ioi (3 : ℝ), h3S_op (h3TP0 n h (by omega) qp) r))
    (hTPr_C : ∀ r ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
      Summable (fun qp : ℕ × ℕ =>
        ∫ ρ in Set.Ioo (3 / Real.sqrt (1 + 9 * τ ^ 2)) τ⁻¹, h3C_op τ (h3TP n h r qp) ρ))
    (hTPr_S : ∀ r ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
      Summable (fun qp : ℕ × ℕ =>
        ∫ r' in Set.Ioi (3 : ℝ), h3S_op (h3TP n h r qp) r')) :
    let hn_pos : 0 < n := by omega
    let r0 : Fin n := ⟨0, hn_pos⟩
    let s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
    ((∑' qp : ℕ × ℕ, ∫ ρ in Set.Ioo s τ⁻¹, h3C_op τ (h3TP0 n h hn_pos qp) ρ) -
     (∑' qp : ℕ × ℕ, ∫ r in Set.Ioi (3 : ℝ), h3S_op (h3TP0 n h hn_pos qp) r)) +
    ((∑ r ∈ Finset.univ.erase r0, (∑' qp : ℕ × ℕ, ∫ ρ in Set.Ioo s τ⁻¹, h3C_op τ (h3TP n h r qp) ρ)) -
     (∑ r ∈ Finset.univ.erase r0, (∑' qp : ℕ × ℕ, ∫ r' in Set.Ioi (3 : ℝ), h3S_op (h3TP n h r qp) r'))) ≤
      (80 / 3 : ℝ) * (n : ℝ) ^ 2 * τ := by
  intro hn_pos r0 s
  let x : ℝ := 1 / (n : ℝ)
  have hn_posR : (0 : ℝ) < n := by positivity
  have hs_pow : s ^ (1 + x) ≤ 4 := h3_s_pow_le hn hτ
  have h0_bound :
      (∑' qp : ℕ × ℕ, ∫ ρ in Set.Ioo s τ⁻¹, h3C_op τ (h3TP0 n h hn_pos qp) ρ) -
      (∑' qp : ℕ × ℕ, ∫ r in Set.Ioi (3 : ℝ), h3S_op (h3TP0 n h hn_pos qp) r) ≤
        2 * τ * s ^ (1 + x) * (10 * (n : ℝ) * ∑' q : ℕ, ‖aCoeff h ((q + 1) * n + r0.val)‖ ^ 2) := by
    rw [← hTP0_C.tsum_sub hTP0_S]
    have hq0 := h3_quad_bound hn hsumm r0 1
    have hle := (hTP0_C.sub hTP0_S).tsum_le_tsum
      (fun qp => by
        have := h3_pair_bound hn hτ hτ3 h r0 (qp.1 + 1) (qp.2 + 1) (fun _ => ⟨by omega, by omega⟩)
        exact this.trans_eq (by simp only [s, x]; ring))
      (hq0.1.mul_left (2 * τ * s ^ (1 + x)))
    have hrhs_eq : ∑' qp : ℕ × ℕ,
        2 * τ * s ^ (1 + x) *
          (‖aCoeff h ((qp.1 + 1) * n + r0.val)‖ * ‖aCoeff h ((qp.2 + 1) * n + r0.val)‖ *
            weightW n (qp.1 + 1) (qp.2 + 1)) =
        2 * τ * s ^ (1 + x) * ∑' qp : ℕ × ℕ,
          ‖aCoeff h ((qp.1 + 1) * n + r0.val)‖ * ‖aCoeff h ((qp.2 + 1) * n + r0.val)‖ *
            weightW n (qp.1 + 1) (qp.2 + 1) := tsum_mul_left
    exact hle.trans (by rw [hrhs_eq]; exact mul_le_mul_of_nonneg_left hq0.2 (by positivity))
  have hother_bound : ∀ r ∈ Finset.univ.erase r0,
      (∑' qp : ℕ × ℕ, ∫ ρ in Set.Ioo s τ⁻¹, h3C_op τ (h3TP n h r qp) ρ) -
      (∑' qp : ℕ × ℕ, ∫ r' in Set.Ioi (3 : ℝ), h3S_op (h3TP n h r qp) r') ≤
        2 * τ * s ^ (1 + x) * (10 * (n : ℝ) * ∑' q : ℕ, ‖aCoeff h (q * n + r.val)‖ ^ 2) := by
    intro r hr
    have hrne : r.val ≠ 0 := fun h0 => (Finset.mem_erase.mp hr).1 (Fin.ext h0)
    rw [← (hTPr_C r hr).tsum_sub (hTPr_S r hr)]
    have hqr := h3_quad_bound hn hsumm r 0
    simp only [add_zero] at hqr
    have hle := ((hTPr_C r hr).sub (hTPr_S r hr)).tsum_le_tsum
      (fun qp => by
        have := h3_pair_bound hn hτ hτ3 h r qp.1 qp.2 (fun h0 => absurd h0 hrne)
        exact this.trans_eq (by simp only [s, x]; ring))
      (hqr.1.mul_left (2 * τ * s ^ (1 + x)))
    have hrhs_eq : ∑' qp : ℕ × ℕ,
        2 * τ * s ^ (1 + x) *
          (‖aCoeff h (qp.1 * n + r.val)‖ * ‖aCoeff h (qp.2 * n + r.val)‖ * weightW n qp.1 qp.2) =
        2 * τ * s ^ (1 + x) * ∑' qp : ℕ × ℕ,
          ‖aCoeff h (qp.1 * n + r.val)‖ * ‖aCoeff h (qp.2 * n + r.val)‖ * weightW n qp.1 qp.2 :=
      tsum_mul_left
    exact hle.trans (by rw [hrhs_eq]; exact mul_le_mul_of_nonneg_left hqr.2 (by positivity))
  have hsum_other :
      (∑ r ∈ Finset.univ.erase r0, (∑' qp : ℕ × ℕ, ∫ ρ in Set.Ioo s τ⁻¹, h3C_op τ (h3TP n h r qp) ρ)) -
      (∑ r ∈ Finset.univ.erase r0, (∑' qp : ℕ × ℕ, ∫ r' in Set.Ioi (3 : ℝ), h3S_op (h3TP n h r qp) r')) ≤
        2 * τ * s ^ (1 + x) * (10 * (n : ℝ) *
          ∑ r ∈ Finset.univ.erase r0, (∑' q : ℕ, ‖aCoeff h (q * n + r.val)‖ ^ 2)) := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ r ∈ Finset.univ.erase r0,
            2 * τ * s ^ (1 + x) * (10 * (n : ℝ) * ∑' q : ℕ, ‖aCoeff h (q * n + r.val)‖ ^ 2) :=
          Finset.sum_le_sum hother_bound
      _ = 2 * τ * s ^ (1 + x) * (10 * (n : ℝ) *
            ∑ r ∈ Finset.univ.erase r0, (∑' q : ℕ, ‖aCoeff h (q * n + r.val)‖ ^ 2)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
  have henergy_split := h3_energy_split hn hsumm henergy
  have hcomb :
      ((∑' qp : ℕ × ℕ, ∫ ρ in Set.Ioo s τ⁻¹, h3C_op τ (h3TP0 n h hn_pos qp) ρ) -
       (∑' qp : ℕ × ℕ, ∫ r in Set.Ioi (3 : ℝ), h3S_op (h3TP0 n h hn_pos qp) r)) +
      ((∑ r ∈ Finset.univ.erase r0, (∑' qp : ℕ × ℕ, ∫ ρ in Set.Ioo s τ⁻¹, h3C_op τ (h3TP n h r qp) ρ)) -
       (∑ r ∈ Finset.univ.erase r0, (∑' qp : ℕ × ℕ, ∫ r' in Set.Ioi (3 : ℝ), h3S_op (h3TP n h r qp) r'))) ≤
        2 * τ * s ^ (1 + x) * (10 * (n : ℝ) * ((n : ℝ) / Real.pi)) := by
    calc _ ≤ 2 * τ * s ^ (1 + x) * (10 * (n : ℝ) * ∑' q : ℕ, ‖aCoeff h ((q + 1) * n + r0.val)‖ ^ 2) +
            2 * τ * s ^ (1 + x) * (10 * (n : ℝ) *
              ∑ r ∈ Finset.univ.erase r0, (∑' q : ℕ, ‖aCoeff h (q * n + r.val)‖ ^ 2)) :=
          add_le_add h0_bound hsum_other
      _ = 2 * τ * s ^ (1 + x) * (10 * (n : ℝ) *
            ((∑' q : ℕ, ‖aCoeff h ((q + 1) * n + r0.val)‖ ^ 2) +
              ∑ r ∈ Finset.univ.erase r0, (∑' q : ℕ, ‖aCoeff h (q * n + r.val)‖ ^ 2))) := by ring
      _ ≤ 2 * τ * s ^ (1 + x) * (10 * (n : ℝ) * ((n : ℝ) / Real.pi)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left henergy_split (by positivity)) (by positivity)
  have hpi3 : (n : ℝ) / Real.pi ≤ (n : ℝ) / 3 :=
    div_le_div_of_nonneg_left hn_posR.le (by norm_num) Real.pi_gt_three.le
  calc _ ≤ 2 * τ * s ^ (1 + x) * (10 * (n : ℝ) * ((n : ℝ) / Real.pi)) := hcomb
    _ ≤ 2 * τ * 4 * (10 * (n : ℝ) * ((n : ℝ) / 3)) := by
        have h1 : 2 * τ * s ^ (1 + x) ≤ 2 * τ * 4 := by nlinarith [hs_pow]
        have h2 : 10 * (n : ℝ) * ((n : ℝ) / Real.pi) ≤ 10 * (n : ℝ) * ((n : ℝ) / 3) :=
          mul_le_mul_of_nonneg_left hpi3 (by positivity)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (80 / 3 : ℝ) * (n : ℝ) ^ 2 * τ := by ring

theorem H3_proof :
  ∀ n : ℕ, 10 ≤ n → n ≤ 15 → ∀ (τ : ℝ) (h : ℕ → ℂ),
    0 < τ → τ ≤ (if n = 10 then (1 / 8800 : ℝ) else 1 / (128 * (n : ℝ) ^ 2)) →
    Summable (fun j : ℕ => ‖h (j + 2)‖ ^ 2) →
    (∑' j : ℕ, ‖h (j + 2)‖ ^ 2) ≤ (n : ℝ) / Real.pi →
    let E : ℝ → ℝ → ℝ := fun ρ θ =>
      (ρ ^ (1 / (n : ℝ) - 1) / (n : ℝ)) *
        ∑ ν : Fin n,
          ‖(1 : ℂ) + ∑' j : ℕ,
            h (j + 2) *
              ((ρ ^ (-(((j + 2 : ℕ) : ℝ) / (n : ℝ))) : ℝ) : ℂ) *
              Complex.exp (-Complex.I *
                ((((j + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi * ((ν : ℕ) : ℝ)) /
                  (n : ℝ) : ℝ) : ℂ))‖ ^ 2 -
      ρ ^ (1 / (n : ℝ) - 1)
    let s : ℝ := 3 / Real.sqrt (1 + 9 * τ ^ 2)
    (∫ ρ in Set.Ioo s τ⁻¹,
      (E ρ (Real.arcsin (τ * ρ)) + E ρ (Real.pi - Real.arcsin (τ * ρ))) /
        Real.sqrt (1 - τ ^ 2 * ρ ^ 2)) -
    (∫ r in Set.Ioi (3 : ℝ), (E r 0 + E r Real.pi)) ≤
      39 * (n : ℝ) ^ 2 * τ + 8 * (n : ℝ) ^ ((3 : ℝ) / 2) * τ ^ (1 - 1 / (n : ℝ)) := by
  intro n hn hn15 τ h hτ hτ0 hsumm henergy E s
  have hn' : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hτ3 : 3 * τ ≤ 1 / 2 := by
    have hden : (6 : ℝ) ≤ 128 * (n : ℝ) ^ 2 := by nlinarith
    have : τ ≤ 1 / 6 := by
      apply hτ0.trans
      interval_cases n <;> norm_num
    linarith
  have hC := h3_curved_integral_split hn hτ hτ3 hsumm henergy
  have hS := h3_straight_integral_split hn hsumm henergy
  have hB1 := h3_b1_bound hn hτ hsumm henergy
  have hB3 := h3_b3_bound hn hτ hτ3 hsumm henergy hC.1 hS.1
  have hB4 := h3_b4_bound hn hτ hτ3 hsumm henergy hC.2.1 hS.2.1 hC.2.2.1 hS.2.2.1
  change (∫ ρ in Set.Ioo s τ⁻¹, h3C_op τ (h3E n h) ρ) -
    (∫ r in Set.Ioi (3 : ℝ), h3S_op (h3E n h) r) ≤ _
  rw [hC.2.2.2, hS.2.2.2]
  have hfinal_const : 64 * (n : ℝ) * τ + (80 / 3 : ℝ) * (n : ℝ) ^ 2 * τ ≤ 39 * (n : ℝ) ^ 2 * τ := by
    have : 64 * (n : ℝ) + (80 / 3 : ℝ) * (n : ℝ) ^ 2 ≤ 39 * (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  linarith [hB1, hB3, hB4, hfinal_const]

end H3Proof

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := H3Proof.H3_proof
