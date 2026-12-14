import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1
import Mathlib

open Polynomial Complex Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

/-!
# Quartic short-arc errors: bounded interval and curved tail

Splits step `H3` of `R1.H2.R1.H4.R2.H2.R1.H1.R1.H3.R1` into its two error bounds
(Zhang, arXiv:2611.12830). Both assume the universal length bound for monic quartics.

* `H1` (`quartic_bounded_interval_comparison`): the core error on `[-5/2, 5/2]` is at most `3/5`.
* `H2` (`quartic_curved_tail_bound` with `curved_relative_arm_lengths` and
  `straight_relative_arm_sum`): the curved-arm error minus the straight two-ray tail integral of
  `q = F(τi)` is at most `29/50`. It also assumes continuity of length under root scaling.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1_H3_R1

/-- Bounded-interval error (Zhang, `quartic_bounded_interval_comparison`). -/
def H1 : Prop :=
  (∀ p : ℂ[X], p.Monic → p.natDegree = 4 →
    μH[1] {z : ℂ | ‖p.eval z‖ = 1} ≤ ENNReal.ofReal (2 * Real.pi - 2 * Real.pi *
      (Real.Gamma (-((4 : ℕ) : ℝ)⁻¹) / Real.Gamma ((1 - ((4 : ℕ) : ℝ)⁻¹) / 2) ^ 2))) →
  ∀ F : ℂ → ℂ[X],
    (∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = 4 ∧ (F β).coeff 3 = 0) →
    (∀ j β, β ∈ ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      (((F β)^2 % (F β).derivative).coeff j) β) →
    (∀ ζ, (F 0).derivative.IsRoot ζ → ∃ r : ℝ, |r| ≤ 1 ∧ (F 0).eval ζ = (r:ℂ)) →
    ∀ τ : ℝ, 0 < τ → τ ≤ 1/72 →
    let q := F ((τ:ℂ)*I)
    let m : ℂ → ℂ := fun w => w / (1 - (τ:ℂ)*I*w)
    let ℓ : (ℂ → ℂ) → Set ℂ → ℝ := fun f S => (μH[1] (f ⁻¹' S)).toReal
    let J : Set ℂ := Complex.ofReal '' Icc (-5/2) (5/2)
    ℓ q.eval (m '' J) - ℓ (fun z => z^4) (m '' J) - (ℓ (F 0).eval J - ℓ (fun z => z^4) J) ≤ 3/5

/-- Curved-tail error (Zhang, `quartic_curved_tail_bound`). -/
def H2 : Prop :=
  (∀ p : ℂ[X], p.Monic → p.natDegree = 4 →
    μH[1] {z : ℂ | ‖p.eval z‖ = 1} ≤ ENNReal.ofReal (2 * Real.pi - 2 * Real.pi *
      (Real.Gamma (-((4 : ℕ) : ℝ)⁻¹) / Real.Gamma ((1 - ((4 : ℕ) : ℝ)⁻¹) / 2) ^ 2))) →
  (∀ p : ℂ[X], p.Monic → 0 < p.natDegree →
    Continuous (fun t : ℂ => μH[1] {z : ℂ | ‖(p.scaleRoots t).eval z‖ = 1})) →
  ∀ F : ℂ → ℂ[X],
    (∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = 4 ∧ (F β).coeff 3 = 0) →
    (∀ j β, β ∈ ball (0:ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      (((F β)^2 % (F β).derivative).coeff j) β) →
    (∀ ζ, (F 0).derivative.IsRoot ζ → ∃ r : ℝ, |r| ≤ 1 ∧ (F 0).eval ζ = (r:ℂ)) →
    ∀ τ : ℝ, 0 < τ → τ ≤ 1/72 →
    let q := F ((τ:ℂ)*I)
    let m : ℂ → ℂ := fun w => w / (1 - (τ:ℂ)*I*w)
    let ℓ : (ℂ → ℂ) → Set ℂ → ℝ := fun f S => (μH[1] (f ⁻¹' S)).toReal
    let A : Set ℂ := m '' (Complex.ofReal '' Ioi (5/2))
    let B : Set ℂ := (fun r : ℝ => m (-r:ℂ)) '' Ioi (5/2)
    let V : ℝ → ℝ := fun r => ((∑' z : q.eval ⁻¹' {(r:ℂ)}, (‖q.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹) +
      ∑' z : q.eval ⁻¹' {-(r:ℂ)}, (‖q.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹).toReal -
        2 * r ^ ((q.natDegree : ℝ)⁻¹ - 1)
    ℓ q.eval A - ℓ (fun z => z^4) A + (ℓ q.eval B - ℓ (fun z => z^4) B) -
      ∫ r in Ioi (5/2:ℝ), V r ≤ 29/50

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 hU hC F hF hder hcv τ hτ hs
  exact ⟨h1 hU F hF hder hcv τ hτ hs, h2 hU hC F hF hder hcv τ hτ hs⟩

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1_H3_R1
