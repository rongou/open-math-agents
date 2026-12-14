import OMAStatements.S_mo_365958
import Mathlib

/-!
Take the Gaussian density p0 and modify it at the single point (t, y) = (1, 1) by adding c.
For t > 0 the modified function is a.e. equal to p0 t, so it is still a density of the Gaussian law.
With a = t = 1 the integrand changes only at s = 1, so the function of x does not depend on c,
while the target value p0 1 1 + c does: it cannot tend to both p0 1 1 + 1 and p0 1 1 + 2.
-/

open MeasureTheory ProbabilityTheory Set Filter in
theorem OMA.solution : type_of% @OMA.S_mo_365958.main := by
  let p0 : ℝ → ℝ → ℝ := fun t y => gaussianPDFReal 0 t.toNNReal y
  let pc : ℝ → ℝ → ℝ → ℝ := fun c t y => p0 t y + if t = 1 ∧ y = 1 then c else 0
  have hae : ∀ c t, (pc c t) =ᵐ[volume] (p0 t) := by
    intro c t
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with y hy
    show p0 t y + (if t = 1 ∧ y = 1 then c else 0) = p0 t y
    rw [if_neg (fun h => hy h.2), add_zero]
  have hgood : ∀ c : ℝ, 0 ≤ c → ∀ t > 0, (∀ y, 0 ≤ pc c t y) ∧ Integrable (pc c t) ∧
      ∀ B : Set ℝ, MeasurableSet B →
        gaussianReal 0 (Real.toNNReal t) B = ENNReal.ofReal (∫ y in B, pc c t y) := by
    intro c hc t ht
    refine ⟨fun y => ?_, ?_, fun B _ => ?_⟩
    · have := gaussianPDFReal_nonneg 0 t.toNNReal y
      show 0 ≤ gaussianPDFReal 0 t.toNNReal y + (if t = 1 ∧ y = 1 then c else 0)
      split_ifs <;> linarith
    · exact (integrable_gaussianPDFReal 0 t.toNNReal).congr (hae c t).symm
    · have hv : t.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr ht).ne'
      rw [gaussianReal_apply_eq_integral 0 hv]
      exact (congrArg ENNReal.ofReal (integral_congr_ae (ae_restrict_of_ae (hae c t)))).symm
  have hΦ : ∀ c x, (∫ s in (0 : ℝ)..1, 1 / s * pc c s 1 * pc c (1 - s) (x - 1)) =
      ∫ s in (0 : ℝ)..1, 1 / s * p0 s 1 * p0 (1 - s) (x - 1) := by
    intro c x
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with s hs hmem
    rw [Set.uIoc_of_le zero_le_one] at hmem
    have hs0 : 1 - s ≠ 1 := by
      intro h
      linarith [hmem.1]
    have e1 : pc c s 1 = p0 s 1 := by
      show p0 s 1 + (if s = 1 ∧ (1 : ℝ) = 1 then c else 0) = p0 s 1
      rw [if_neg (fun h => hs h.1), add_zero]
    have e2 : pc c (1 - s) (x - 1) = p0 (1 - s) (x - 1) := by
      show p0 (1 - s) (x - 1) + (if 1 - s = 1 ∧ x - 1 = 1 then c else 0) = p0 (1 - s) (x - 1)
      rw [if_neg (fun h => hs0 h.1), add_zero]
    rw [e1, e2]
  let Φ := fun x : ℝ => ∫ s in (0 : ℝ)..1, 1 / s * p0 s 1 * p0 (1 - s) (x - 1)
  have hval : ∀ c : ℝ, pc c 1 1 = p0 1 1 + c := by
    intro c
    show p0 1 1 + (if (1 : ℝ) = 1 ∧ (1 : ℝ) = 1 then c else 0) = p0 1 1 + c
    rw [if_pos ⟨rfl, rfl⟩]
  by_cases h : Tendsto Φ (nhdsWithin 1 (Iio 1)) (nhds (p0 1 1 + 1))
  · refine ⟨pc 2, hgood 2 (by norm_num), 1, one_pos, 1, one_pos, fun h2 => ?_⟩
    have h2' : Tendsto Φ (nhdsWithin 1 (Iio 1)) (nhds (p0 1 1 + 2)) := by
      rw [← hval 2]
      exact Tendsto.congr (hΦ 2) h2
    have := tendsto_nhds_unique h h2'
    linarith
  · refine ⟨pc 1, hgood 1 (by norm_num), 1, one_pos, 1, one_pos, fun h1 => h ?_⟩
    rw [← hval 1]
    exact Tendsto.congr (hΦ 1) h1
