import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R1
import Mathlib

open Polynomial Complex Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology Pointwise

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R1_H2_R1

/-! The quartic family comparison, split along Zhang's three closed radical charts
(`quartic_all_chart_comparisons`; the fourth chart is the complex conjugate of the third).
With `R t = sqrt (1 + (1 - t^2) + (1 - t^2)^2)`, `U t = sqrt (2 R t + 3 - t^2)` and
`V t = sqrt 3 (1 - t^2) / U t`, the three sheets are `t + U t`, `t - U t` and
`- t + i V t` for `t ∈ [0, 1]`. `H4` is the algebraic covering of the family by the
charts, with the normalized comparison abstracted as a predicate `P`. -/

def H1 : Prop := ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ ζ : ℂ, ζ = (t : ℂ) + (Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) →
    ∀ w : ℂ, (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) *
      limUnder atTop (fun R : ℝ => 8 * R -
        (μH[1] ((X ^ 4 + C (-2 - 2 / 3 * ζ ^ 2) * X ^ 2 + C (8 / 3 * ζ - 8 / 27 * ζ ^ 3) * X +
          C (1 + 8 / 3 * ζ + 10 / 9 * ζ ^ 2 - ζ ^ 4 / 27) : ℂ[X]).eval ⁻¹'
          ((fun t : ℝ => w + ζ / (‖ζ‖ : ℂ) * (t : ℂ)) '' Icc (-(R ^ 4)) (R ^ 4)))).toReal)

def H2 : Prop := ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ ζ : ℂ, ζ = (t : ℂ) - (Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) →
    ∀ w : ℂ, (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) *
      limUnder atTop (fun R : ℝ => 8 * R -
        (μH[1] ((X ^ 4 + C (-2 - 2 / 3 * ζ ^ 2) * X ^ 2 + C (8 / 3 * ζ - 8 / 27 * ζ ^ 3) * X +
          C (1 + 8 / 3 * ζ + 10 / 9 * ζ ^ 2 - ζ ^ 4 / 27) : ℂ[X]).eval ⁻¹'
          ((fun t : ℝ => w + ζ / (‖ζ‖ : ℂ) * (t : ℂ)) '' Icc (-(R ^ 4)) (R ^ 4)))).toReal)

def H3 : Prop := ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ ζ : ℂ, ζ = -(t : ℂ) + Complex.I * ((Real.sqrt 3 * (1 - t ^ 2) / Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) : ℂ) →
    ∀ w : ℂ, (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) *
      limUnder atTop (fun R : ℝ => 8 * R -
        (μH[1] ((X ^ 4 + C (-2 - 2 / 3 * ζ ^ 2) * X ^ 2 + C (8 / 3 * ζ - 8 / 27 * ζ ^ 3) * X +
          C (1 + 8 / 3 * ζ + 10 / 9 * ζ ^ 2 - ζ ^ 4 / 27) : ℂ[X]).eval ⁻¹'
          ((fun t : ℝ => w + ζ / (‖ζ‖ : ℂ) * (t : ℂ)) '' Icc (-(R ^ 4)) (R ^ 4)))).toReal)

def H4 : Prop := ∀ P : ℂ → Prop, (∀ ζ : ℂ, P ζ ↔ (∀ w : ℂ, (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) *
      limUnder atTop (fun R : ℝ => 8 * R -
        (μH[1] ((X ^ 4 + C (-2 - 2 / 3 * ζ ^ 2) * X ^ 2 + C (8 / 3 * ζ - 8 / 27 * ζ ^ 3) * X +
          C (1 + 8 / 3 * ζ + 10 / 9 * ζ ^ 2 - ζ ^ 4 / 27) : ℂ[X]).eval ⁻¹'
          ((fun t : ℝ => w + ζ / (‖ζ‖ : ℂ) * (t : ℂ)) '' Icc (-(R ^ 4)) (R ^ 4)))).toReal))) →
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ ζ : ℂ, ζ = (t : ℂ) + (Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) → P ζ) →
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ ζ : ℂ, ζ = (t : ℂ) - (Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) → P ζ) →
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ ζ : ℂ, ζ = -(t : ℂ) + Complex.I * ((Real.sqrt 3 * (1 - t ^ 2) / Real.sqrt (2 * Real.sqrt (1 + (1 - t ^ 2) + (1 - t ^ 2) ^ 2) + 3 - t ^ 2) : ℝ) : ℂ) → P ζ) →
    ∀ ζ : ℂ, ∀ ν : ℝ, 0 ≤ ν → ν ≤ 1 →
      ζ ^ 4 - 6 * ζ ^ 2 + 8 * (2 * (ν : ℂ) - 1) * ζ - 3 = 0 → P ζ

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 ζ ν hν0 hν1 heq
  exact h4 (fun ζ => ∀ w : ℂ, (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) *
      limUnder atTop (fun R : ℝ => 8 * R -
        (μH[1] ((X ^ 4 + C (-2 - 2 / 3 * ζ ^ 2) * X ^ 2 + C (8 / 3 * ζ - 8 / 27 * ζ ^ 3) * X +
          C (1 + 8 / 3 * ζ + 10 / 9 * ζ ^ 2 - ζ ^ 4 / 27) : ℂ[X]).eval ⁻¹'
          ((fun t : ℝ => w + ζ / (‖ζ‖ : ℂ) * (t : ℂ)) '' Icc (-(R ^ 4)) (R ^ 4)))).toReal)) (fun _ => Iff.rfl) h1 h2 h3 ζ ν hν0 hν1 heq

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R1_H2_R1
