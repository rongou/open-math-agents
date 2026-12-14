import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1
import Mathlib

open Polynomial Complex Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology Pointwise

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R1

/-! Certified quartic collinear line deficit, split into three independent facts
(Zhang, `exists_affine_line_deficit_limit`, `quartic_line_comparison_of_normalized`,
`QuarticCertifiedLine`):

* `H1`: for every monic quartic and every unit direction the finite-truncation
  deficit `8 R - length` converges (a measure-theoretic fact, no certificate).
* `H2`: the normalized quartic comparison for every root `ζ` of the one-parameter
  family `ζ^4 - 6 ζ^2 + 8 (2 ν - 1) ζ - 3 = 0`, `ν ∈ [0, 1]`, stated for the centered
  quartic `X^4 - (2 + 2ζ²/3) X² + ... ` with target direction `ζ / ‖ζ‖`. This is the
  certificate part.
* `H3`: the algebraic normalization bridge from `H2` to the collinear line deficit
  bound for an arbitrary monic quartic with at least two distinct collinear critical
  values. -/

def H1 : Prop := ∀ p : ℂ[X], p.Monic → p.natDegree = 4 → ∀ w₀ u : ℂ, ‖u‖ = 1 →
    ∃ D : ℝ, Tendsto (fun R : ℝ => 8 * R -
      (μH[1] (p.eval ⁻¹' ((fun t : ℝ => w₀ + u * (t : ℂ)) '' Icc (-(R ^ 4)) (R ^ 4)))).toReal)
      atTop (𝓝 D)

def H2 : Prop := ∀ ζ : ℂ, ∀ ν : ℝ, 0 ≤ ν → ν ≤ 1 →
    ζ ^ 4 - 6 * ζ ^ 2 + 8 * (2 * (ν : ℂ) - 1) * ζ - 3 = 0 →
    ∀ w : ℂ, (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) *
      limUnder atTop (fun R : ℝ => 8 * R -
        (μH[1] ((X ^ 4 + C (-2 - 2 / 3 * ζ ^ 2) * X ^ 2 + C (8 / 3 * ζ - 8 / 27 * ζ ^ 3) * X +
          C (1 + 8 / 3 * ζ + 10 / 9 * ζ ^ 2 - ζ ^ 4 / 27) : ℂ[X]).eval ⁻¹'
          ((fun t : ℝ => w + ζ / (‖ζ‖ : ℂ) * (t : ℂ)) '' Icc (-(R ^ 4)) (R ^ 4)))).toReal)

def H3 : Prop :=
  (∀ ζ : ℂ, ∀ ν : ℝ, 0 ≤ ν → ν ≤ 1 →
    ζ ^ 4 - 6 * ζ ^ 2 + 8 * (2 * (ν : ℂ) - 1) * ζ - 3 = 0 →
    ∀ w : ℂ, (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) *
      limUnder atTop (fun R : ℝ => 8 * R -
        (μH[1] ((X ^ 4 + C (-2 - 2 / 3 * ζ ^ 2) * X ^ 2 + C (8 / 3 * ζ - 8 / 27 * ζ ^ 3) * X +
          C (1 + 8 / 3 * ζ + 10 / 9 * ζ ^ 2 - ζ ^ 4 / 27) : ℂ[X]).eval ⁻¹'
          ((fun t : ℝ => w + ζ / (‖ζ‖ : ℂ) * (t : ℂ)) '' Icc (-(R ^ 4)) (R ^ 4)))).toReal)) →
  ∀ p : ℂ[X], p.Monic → p.natDegree = 4 →
    (∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y) →
    ∀ w₀ u : ℂ, ‖u‖ = 1 →
    (∀ z, p.derivative.IsRoot z → ∃ t : ℝ, p.eval z = w₀ + u * (t : ℂ)) →
    ∀ D : ℝ, Tendsto (fun R : ℝ => 8 * R -
        (μH[1] (p.eval ⁻¹' ((fun t : ℝ => w₀ + u * (t : ℂ)) '' Icc (-(R ^ 4)) (R ^ 4)))).toReal)
        atTop (𝓝 D) →
      (29 / 20 : ℝ) *
        (diam {v : ℂ | ∃ z, p.derivative.IsRoot z ∧ p.eval z = v} / 2) ^ ((4 : ℝ)⁻¹) ≤ D

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 p hp hd hpair w₀ u hu hline
  obtain ⟨D, hD⟩ := h1 p hp hd w₀ u hu
  exact ⟨D, hD, h3 h2 p hp hd hpair w₀ u hu hline D hD⟩

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H2_R1
