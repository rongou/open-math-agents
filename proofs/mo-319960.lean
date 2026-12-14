import OMAStatements.S_mo_319960
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory

namespace OMA.P_mo_319960

private lemma cauchy_schwarz_integral {X : Type} [MeasurableSpace X] (μ : Measure X)
    (g f : X → ℝ) (hg_m : AEStronglyMeasurable g μ) (hf_m : AEStronglyMeasurable f μ)
    (hg : Integrable (fun y => (g y) ^ 2) μ) (hf : Integrable (fun y => (f y) ^ 2) μ) :
    (∫ y, g y * f y ∂μ) ^ 2 ≤ (∫ y, (g y) ^ 2 ∂μ) * (∫ y, (f y) ^ 2 ∂μ) := by
  have hgf : Integrable (fun y => g y * f y) μ := by
    refine Integrable.mono' ((hg.add hf).div_const 2) (hg_m.mul hf_m) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs]
    have h1 : g y * f y ≤ ((g y) ^ 2 + (f y) ^ 2) / 2 := by nlinarith [sq_nonneg (g y - f y)]
    have h2 : -(g y * f y) ≤ ((g y) ^ 2 + (f y) ^ 2) / 2 := by nlinarith [sq_nonneg (g y + f y)]
    dsimp only [Pi.add_apply]
    exact abs_le.2 ⟨by linarith, h1⟩
  set A := ∫ y, (g y) ^ 2 ∂μ
  set B := ∫ y, g y * f y ∂μ
  set C := ∫ y, (f y) ^ 2 ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := by
    intro t
    have hnonneg : 0 ≤ ∫ y, ((g y) ^ 2 - 2 * t * (g y * f y) + t ^ 2 * (f y) ^ 2) ∂μ := by
      refine integral_nonneg fun y => ?_
      have : (g y) ^ 2 - 2 * t * (g y * f y) + t ^ 2 * (f y) ^ 2 = (g y - t * f y) ^ 2 := by ring
      rw [this]
      exact sq_nonneg _
    have h1 : Integrable (fun y => 2 * t * (g y * f y)) μ := hgf.const_mul (2 * t)
    have h12 : Integrable (fun y => (g y) ^ 2 - 2 * t * (g y * f y)) μ := hg.sub h1
    have h2 : Integrable (fun y => t ^ 2 * (f y) ^ 2) μ := hf.const_mul (t ^ 2)
    rw [integral_add h12 h2, integral_sub hg h1,
      integral_const_mul, integral_const_mul] at hnonneg
    exact hnonneg
  have hC : 0 ≤ C := integral_nonneg fun y => sq_nonneg (f y)
  rcases eq_or_lt_of_le hC with hC0 | hCpos
  · have hB0 : B = 0 := by
      by_contra hB
      have h1 := hquad ((A + 1) / (2 * B))
      rw [← hC0] at h1
      have hcalc : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by
        field_simp [hB]
      linarith
    rw [hB0, ← hC0]
    norm_num
  · have h1 := hquad (B / C)
    have hcalc : (A - 2 * (B / C) * B + (B / C) ^ 2 * C) * C = A * C - B ^ 2 := by
      field_simp [hCpos.ne']
      ring
    have hmul : 0 ≤ (A - 2 * (B / C) * B + (B / C) ^ 2 * C) * C :=
      mul_nonneg h1 hCpos.le
    linarith

end OMA.P_mo_319960

theorem OMA.solution : type_of% @OMA.S_mo_319960.main := by
  intro X _ μ K f hKm hfm hK2 hf2 hKint hTfm
  have hpt : ∀ x, (∫ y, K x y * f y ∂μ) ^ 2 ≤ (∫ y, (K x y) ^ 2 ∂μ) * (∫ y, (f y) ^ 2 ∂μ) :=
    fun x => OMA.P_mo_319960.cauchy_schwarz_integral μ (K x) f (hKm x) hfm (hK2 x) hf2
  have hdom : Integrable (fun x => (∫ y, (K x y) ^ 2 ∂μ) * (∫ y, (f y) ^ 2 ∂μ)) μ :=
    hKint.mul_const _
  have hTint : Integrable (fun x => (∫ y, K x y * f y ∂μ) ^ 2) μ := by
    refine Integrable.mono' hdom (hTfm.pow 2) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt x
  refine ⟨hTint, ?_⟩
  calc
    ∫ x, (∫ y, K x y * f y ∂μ) ^ 2 ∂μ
        ≤ ∫ x, (∫ y, (K x y) ^ 2 ∂μ) * (∫ y, (f y) ^ 2 ∂μ) ∂μ :=
          integral_mono hTint hdom hpt
    _ = (∫ x, ∫ y, (K x y) ^ 2 ∂μ ∂μ) * (∫ y, (f y) ^ 2 ∂μ) :=
          integral_mul_const _ _
