import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1
import Mathlib

open Polynomial Complex Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

/-!
# Quartic short-arc target-circle bound: universal bound, continuity, errors, gluing

Splits step `H3` of `R1.H2.R1.H4.R2.H2.R1.H1.R1` (Zhang, arXiv:2611.12830,
`quartic_short_arc_family_comparison` with `inverse_moved_real_length_eq_circle`).
Write `q = F(τi)`, `m(w) = w / (1 - τ i w)` and `ℓ f S = μH[1](f⁻¹ S)`.

* `H1` (`length_le_mobiusUniversalBound`, `n = 4`): lemniscate length of a monic quartic is
  at most `2π - 2π Γ(-1/4) / Γ(3/8)^2`.
* `H2` (`continuous_length_scaleRoots`): the lemniscate length of `p.scaleRoots t` is
  continuous in `t`.
* `H3` (bounded interval and curved tail errors): given `H1` and `H2`, the core error is at
  most `3/5` (`quartic_bounded_interval_comparison`) and the curved-arm error minus the
  straight-tail integral of `q` is at most `29/50` (`quartic_curved_tail_bound` with
  `curved_relative_arm_lengths`, `straight_relative_arm_sum`).
* `H4` (gluing): given `H1`, `H2` and the two error bounds, the target inequality holds
  (`quartic_straight_tail_comparison` (`9/40`), `lineDeficit_eq_core_sub_tail`,
  `inverse_moved_real_partition_toReal`, `inverse_moved_real_length_eq_circle`, `length_lt_top`).
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1

/-- Universal length bound for monic quartics (Zhang, `length_le_mobiusUniversalBound`, `n = 4`). -/
def H1 : Prop := ∀ p : ℂ[X], p.Monic → p.natDegree = 4 →
    μH[1] {z : ℂ | ‖p.eval z‖ = 1} ≤ ENNReal.ofReal (2 * Real.pi - 2 * Real.pi *
      (Real.Gamma (-((4 : ℕ) : ℝ)⁻¹) / Real.Gamma ((1 - ((4 : ℕ) : ℝ)⁻¹) / 2) ^ 2))

/-- Continuity of lemniscate length under root scaling (Zhang, `continuous_length_scaleRoots`). -/
def H2 : Prop := ∀ p : ℂ[X], p.Monic → 0 < p.natDegree →
    Continuous (fun t : ℂ => μH[1] {z : ℂ | ‖(p.scaleRoots t).eval z‖ = 1})

/-- Bounded-interval and curved-tail errors of the quartic flow at `τ i` (Zhang,
`quartic_bounded_interval_comparison`, `quartic_curved_tail_bound`). -/
def H3 : Prop :=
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
    let J : Set ℂ := Complex.ofReal '' Icc (-5/2) (5/2)
    let A : Set ℂ := m '' (Complex.ofReal '' Ioi (5/2))
    let B : Set ℂ := (fun r : ℝ => m (-r:ℂ)) '' Ioi (5/2)
    let V : ℝ → ℝ := fun r => ((∑' z : q.eval ⁻¹' {(r:ℂ)}, (‖q.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹) +
      ∑' z : q.eval ⁻¹' {-(r:ℂ)}, (‖q.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹).toReal -
        2 * r ^ ((q.natDegree : ℝ)⁻¹ - 1)
    ℓ q.eval (m '' J) - ℓ (fun z => z^4) (m '' J) - (ℓ (F 0).eval J - ℓ (fun z => z^4) J) ≤ 3/5 ∧
    ℓ q.eval A - ℓ (fun z => z^4) A + (ℓ q.eval B - ℓ (fun z => z^4) B) -
      ∫ r in Ioi (5/2:ℝ), V r ≤ 29/50

/-- Gluing the three error bounds into the target-circle comparison (Zhang,
`short_arc_comparison_from_errors`, `quartic_straight_tail_comparison`,
`inverse_moved_real_length_eq_circle`). -/
def H4 : Prop :=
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
    let J : Set ℂ := Complex.ofReal '' Icc (-5/2) (5/2)
    let A : Set ℂ := m '' (Complex.ofReal '' Ioi (5/2))
    let B : Set ℂ := (fun r : ℝ => m (-r:ℂ)) '' Ioi (5/2)
    let V : ℝ → ℝ := fun r => ((∑' z : q.eval ⁻¹' {(r:ℂ)}, (‖q.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹) +
      ∑' z : q.eval ⁻¹' {-(r:ℂ)}, (‖q.derivative.eval z.1‖₊ : ℝ≥0∞)⁻¹).toReal -
        2 * r ^ ((q.natDegree : ℝ)⁻¹ - 1)
    ℓ q.eval (m '' J) - ℓ (fun z => z^4) (m '' J) - (ℓ (F 0).eval J - ℓ (fun z => z^4) J) ≤ 3/5 →
    ℓ q.eval A - ℓ (fun z => z^4) A + (ℓ q.eval B - ℓ (fun z => z^4) B) -
      ∫ r in Ioi (5/2:ℝ), V r ≤ 29/50 →
    let T := sphere (((1/(2*τ):ℝ):ℂ)*I) (1/(2*τ))
    let L := μH[1] (q.eval ⁻¹' T)
    let M := μH[1] ((fun z : ℂ => z^4) ⁻¹' T)
    L ≠ ⊤ ∧ M ≠ ⊤ ∧
    limUnder atTop (fun R : ℝ => 8*R -
      (μH[1] ((F 0).eval ⁻¹' (Complex.ofReal '' Icc (-(R^4)) (R^4)))).toReal)
      - (281/200:ℝ) ≤ M.toReal - L.toReal

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1.H3 := by
  intro hU hC hE hG F hF hder hcv τ hτ hs
  have he := hE hU hC F hF hder hcv τ hτ hs
  exact hG hU hC F hF hder hcv τ hτ hs he.1 he.2

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H2_R1_H1_R1_H3_R1
