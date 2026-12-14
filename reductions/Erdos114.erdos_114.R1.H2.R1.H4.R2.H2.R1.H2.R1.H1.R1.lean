import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1
import Mathlib

open Polynomial Complex Metric Set MeasureTheory Filter Topology

/-!
# Quartic line comparison: certified charts and geometry

Splits step `H1` of `R1.H2.R1.H4.R2.H2.R1.H2.R1` (Zhang's `quartic_line_comparison`) into:

* `H1` (the interval certificates of Zhang's `QuarticCertificates.Branch0/1/2`): along the three
  closed charts `ζ(t)`, `t ∈ [0, 1]`, of normalized critical-value configurations, the normalized
  centered quartic
  `X^4 + (-2 - 2ζ²/3) X^2 + (8ζ/3 - 8ζ³/27) X + (1 + 8ζ/3 + 10ζ²/9 - ζ⁴/27)`
  has affine line deficit along `w₀ + (ζ / |ζ|) ℝ` strictly larger than
  `(29/20) (3 / (8 |ζ|))^(-1/4)`.
* `H2` (Zhang's `quartic_line_comparison_of_charts`): the chart bound implies the comparison
  `(29/20) √√(diam / 2) < lim (8 R - μH[1] (p ⁻¹' (w₀ + u [-R⁴, R⁴])))` for every monic quartic
  with distinct collinear critical values, including existence of the limit.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1

/-- Certified chart comparison (Zhang, `quarticComparison_of_three_charts` hypothesis). -/
def H1 : Prop := ∀ t ∈ Icc (0 : ℝ) 1, ∀ ζ w₀ : ℂ, ∀ D : ℝ,
    (ζ = (t : ℂ) + ((Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) : ℂ) ∨
      ζ = (t : ℂ) - ((Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) : ℂ) ∨
      ζ = -(t : ℂ) + I * ((Real.sqrt 3 * (1 - t ^ 2) /
        Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) : ℂ)) →
    Tendsto (fun R : ℝ => 8 * R -
        (μH[1] ((X ^ 4 + C (-2 - 2 / 3 * ζ ^ 2) * X ^ 2 + C (8 / 3 * ζ - 8 / 27 * ζ ^ 3) * X +
            C (1 + 8 / 3 * ζ + 10 / 9 * ζ ^ 2 - ζ ^ 4 / 27)).eval ⁻¹'
          ((fun x : ℝ => w₀ + ζ / (‖ζ‖ : ℂ) * (x : ℂ)) '' Icc (-(R ^ 4)) (R ^ 4)))).toReal)
      atTop (𝓝 D) →
    (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) * D

/-- Geometric reduction of the line comparison to the charts
(Zhang, `quartic_line_comparison_of_charts`). -/
def H2 : Prop :=
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ ζ w₀ : ℂ, ∀ D : ℝ,
      (ζ = (t : ℂ) + ((Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) : ℂ) ∨
        ζ = (t : ℂ) - ((Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) : ℂ) ∨
        ζ = -(t : ℂ) + I * ((Real.sqrt 3 * (1 - t ^ 2) /
          Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) : ℂ)) →
      Tendsto (fun R : ℝ => 8 * R -
          (μH[1] ((X ^ 4 + C (-2 - 2 / 3 * ζ ^ 2) * X ^ 2 + C (8 / 3 * ζ - 8 / 27 * ζ ^ 3) * X +
              C (1 + 8 / 3 * ζ + 10 / 9 * ζ ^ 2 - ζ ^ 4 / 27)).eval ⁻¹'
            ((fun x : ℝ => w₀ + ζ / (‖ζ‖ : ℂ) * (x : ℂ)) '' Icc (-(R ^ 4)) (R ^ 4)))).toReal)
        atTop (𝓝 D) →
      (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) * D) →
    ∀ p : ℂ[X], p.Monic → p.natDegree = 4 →
      (∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y) →
      ∀ w₀ u : ℂ, ‖u‖ = 1 →
      (∀ z, p.derivative.IsRoot z → ∃ t : ℝ, p.eval z = w₀ + u * (t : ℂ)) →
      ∃ D : ℝ, Tendsto (fun R : ℝ => 8 * R -
          (μH[1] (p.eval ⁻¹' ((fun t : ℝ => w₀ + u * (t : ℂ)) '' Icc (-(R ^ 4)) (R ^ 4)))).toReal)
          atTop (𝓝 D) ∧
        (29 / 20 : ℝ) *
          Real.sqrt (Real.sqrt (diam {v : ℂ | ∃ z, p.derivative.IsRoot z ∧ p.eval z = v} / 2)) < D

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1.H1
  intro p hp hd hpair w₀ u hu hl
  obtain ⟨D, hD, hlt⟩ := h2 h1 p hp hd hpair w₀ u hu hl
  refine ⟨D, hD, ?_⟩
  set δ := diam {v : ℂ | ∃ z, p.derivative.IsRoot z ∧ p.eval z = v} / 2
  have hδ : 0 ≤ δ := div_nonneg diam_nonneg (by norm_num)
  have hq : Real.sqrt (Real.sqrt δ) = δ ^ ((4 : ℝ)⁻¹) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hδ]
    norm_num
  rw [← hq]
  exact hlt.le

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1_H1_R1
