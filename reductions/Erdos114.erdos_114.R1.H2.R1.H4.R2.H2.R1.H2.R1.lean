import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1
import Mathlib

open Polynomial Complex Metric Set MeasureTheory Filter Topology
open scoped ENNReal

/-!
# Quartic coefficient-mass bound: split into Zhang's three ingredients

The target (`H2` of `R1.H2.R1.H4.R2.H2.R1`) is Zhang's `quartic_coefficient_mass_bound_real`
(arXiv:2611.12830). Its proof combines three independent facts, which are the leaves here.

* `H1` (`quartic_line_comparison`, the certified chart computation): for a monic quartic whose
  critical values are distinct and lie on the line `w₀ + u ℝ`, the affine line deficit
  `lim_{R → ∞} (8 R - μH[1] (p ⁻¹' (w₀ + u [-R⁴, R⁴])))` exists and is at least
  `(29/20) (diam / 2)^(1/4)`.
* `H2` (`length_add_first_excess_diameter_le_of_line_bound`, the Möbius boundary mass): every
  line-deficit bound `L (diam / 2)^(1/4)` for centered quartics with collinear critical values
  lifts to the circle: length, plus first source-coefficient excess, plus `L (diam / 2)^(1/4)`,
  is at most `2π - 2π Γ(-1/4) / Γ(3/8)^2`.
* `H3` (`quartic_first_exterior_energy`): the first excess
  `∫_{|p| = 1} |(1/2) (p^2 / p')'|^2 dμH[1] - 2π (5/8)^2` is at least
  `(9π/32) |3 c₀ / 8 - 7 c₂^2 / 128|^2`.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1

/-- Certified quartic line comparison (Zhang, `quartic_line_comparison`). -/
def H1 : Prop := ∀ p : ℂ[X], p.Monic → p.natDegree = 4 →
    (∃ x y : ℂ, p.derivative.IsRoot x ∧ p.derivative.IsRoot y ∧ p.eval x ≠ p.eval y) →
    ∀ w₀ u : ℂ, ‖u‖ = 1 →
    (∀ z, p.derivative.IsRoot z → ∃ t : ℝ, p.eval z = w₀ + u * (t : ℂ)) →
    ∃ D : ℝ, Tendsto (fun R : ℝ => 8 * R -
        (μH[1] (p.eval ⁻¹' ((fun t : ℝ => w₀ + u * (t : ℂ)) '' Icc (-(R ^ 4)) (R ^ 4)))).toReal)
        atTop (𝓝 D) ∧
      (29 / 20 : ℝ) *
        (diam {v : ℂ | ∃ z, p.derivative.IsRoot z ∧ p.eval z = v} / 2) ^ ((4 : ℝ)⁻¹) ≤ D

/-- Möbius boundary mass with the first excess and a line-deficit bound
(Zhang, `length_add_first_excess_diameter_le_of_line_bound` at `n = 4`). -/
def H2 : Prop := ∀ L : ℝ, 0 ≤ L →
    (∀ q : ℂ[X], q.Monic → q.natDegree = 4 → q.coeff (q.natDegree - 1) = 0 →
      (∃ x y : ℂ, q.derivative.IsRoot x ∧ q.derivative.IsRoot y ∧ q.eval x ≠ q.eval y) →
      ∀ w₀ u : ℂ, ‖u‖ = 1 →
      (∀ z, q.derivative.IsRoot z → ∃ t : ℝ, q.eval z = w₀ + u * (t : ℂ)) →
      ∃ D : ℝ, Tendsto (fun R : ℝ => 8 * R -
          (μH[1] (q.eval ⁻¹' ((fun t : ℝ => w₀ + u * (t : ℂ)) '' Icc (-(R ^ 4)) (R ^ 4)))).toReal)
          atTop (𝓝 D) ∧
        L * (diam {v : ℂ | ∃ z, q.derivative.IsRoot z ∧ q.eval z = v} / 2) ^ ((4 : ℝ)⁻¹) ≤ D) →
    ∀ p : ℂ[X], p.Monic → p.natDegree = 4 → p.coeff (p.natDegree - 1) = 0 →
      (∀ z, p.derivative.IsRoot z → ‖p.eval z‖ = 1) →
      Erdos114.lemniscateLength p ≠ ⊤ ∧
      (Erdos114.lemniscateLength p).toReal +
          ((∫⁻ z in Erdos114.lemniscate p,
              ENNReal.ofReal (‖(C (1 / 2 : ℂ) * (p ^ 2 / p.derivative).derivative).eval z‖ ^ 2)
              ∂(μH[1] : Measure ℂ)).toReal - 2 * Real.pi * (5 / 8) ^ 2) +
          L * (diam {v : ℂ | ∃ z, p.derivative.IsRoot z ∧ p.eval z = v} / 2) ^ ((4 : ℝ)⁻¹) ≤
        2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / 4 : ℝ)) / Real.Gamma (3 / 8 : ℝ) ^ 2

/-- First exterior energy of a centered quartic (Zhang, `quartic_first_exterior_energy`). -/
def H3 : Prop := ∀ p : ℂ[X], p.Monic → p.natDegree = 4 → p.coeff (p.natDegree - 1) = 0 →
    (∀ z, p.derivative.IsRoot z → ‖p.eval z‖ = 1) →
    (9 * Real.pi / 32) * ‖3 * p.coeff 0 / 8 - 7 * (p.coeff 2) ^ 2 / 128‖ ^ 2 ≤
      (∫⁻ z in Erdos114.lemniscate p,
          ENNReal.ofReal (‖(C (1 / 2 : ℂ) * (p ^ 2 / p.derivative).derivative).eval z‖ ^ 2)
          ∂(μH[1] : Measure ℂ)).toReal - 2 * Real.pi * (5 / 8) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1.H2 := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1.H2
  intro p hp hd hc hcv
  obtain ⟨hfin, hmass⟩ := h2 (29 / 20) (by norm_num)
    (fun q hq hdq _ hpair w₀ u hu hl => h1 q hq hdq hpair w₀ u hu hl) p hp hd hc hcv
  have he := h3 p hp hd hc hcv
  refine ⟨hfin, ?_⟩
  linarith

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H2_R1
