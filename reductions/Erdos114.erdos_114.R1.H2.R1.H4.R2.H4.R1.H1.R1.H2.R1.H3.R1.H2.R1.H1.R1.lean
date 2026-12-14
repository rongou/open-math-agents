import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal

/-- Exterior multiplier and its normalized Jacobian square root. -/
def H1 : Prop :=
  ∀ q : ℂ[X], q.Monic → q.natDegree = 8 → q.coeff (8-1) = 0 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    ∃ g H : ℂ → ℂ, g 0 = 1 ∧ AnalyticOnNhd ℂ g (Metric.ball 0 1) ∧
    (∀ t ∈ Metric.ball (0:ℂ) 1, ∑ k ∈ Finset.range (8+1),
      q.coeff k * t^(8-k) * (g t)^k = 1) ∧
    H 0 = 1 ∧ AnalyticOnNhd ℂ H (Metric.ball 0 1) ∧
    (∀ t ∈ Metric.ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t)

/-- Lower bound for the selected coefficient from the chord disk. -/
def H2 : Prop :=
  ∀ q : ℂ[X], q.Monic → q.natDegree = 8 → q.coeff (8-1) = 0 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    ∀ δ : ℝ, δ = Metric.diam (q.eval '' {z | q.derivative.IsRoot z}) / 2 → 0 < δ →
    ∀ g H : ℂ → ℂ, g 0 = 1 → AnalyticOnNhd ℂ g (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, ∑ k ∈ Finset.range (8+1),
      q.coeff k * t^(8-k) * (g t)^k = 1) →
    H 0 = 1 → AnalyticOnNhd ℂ H (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t) →
    ∀ C : ℝ, 0 ≤ C → C^2+δ^2 ≤ 1 → δ ≤ 4/5 →
      ((1-(8:ℝ)⁻¹)/2)*C-(53/100:ℝ)*δ ≤ ‖iteratedDeriv 8 H 0 / ((Nat.factorial 8) : ℂ)‖

/-- Selected exterior coefficient mass and line contribution. -/
def H3 : Prop :=
  ∀ q : ℂ[X], q.Monic → q.natDegree = 8 → q.coeff (8-1) = 0 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    (∀ r : ℂ[X], r.Monic → r.natDegree = 8 → Erdos114.lemniscateLength r ≤ Erdos114.lemniscateLength q) →
    ∀ δ : ℝ, δ = Metric.diam (q.eval '' {z | q.derivative.IsRoot z}) / 2 → 0 < δ →
    ∀ g H : ℂ → ℂ, g 0 = 1 → AnalyticOnNhd ℂ g (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, ∑ k ∈ Finset.range (8+1),
      q.coeff k * t^(8-k) * (g t)^k = 1) →
    H 0 = 1 → AnalyticOnNhd ℂ H (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t) →
    Erdos114.lemniscateLength q + ENNReal.ofReal ((1589/1000:ℝ)*(2*Real.pi*((1-(8:ℝ)⁻¹)/2)^2*‖iteratedDeriv 8 H 0 / ((Nat.factorial 8) : ℂ)‖^2)) +
      ENNReal.ofReal ((77/100:ℝ)*δ^(8:ℝ)⁻¹*((1 + ((8:ℝ)⁻¹)^2 * (1 - δ^2)))) ≤
        ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (8 : ℝ))) / Real.Gamma ((1 - 1 / (8 : ℝ)) / 2) ^ 2)

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 q hq hd hc hm hu δ hδ hpos
  obtain ⟨g,H,hg0,hga,hg,hH0,hHa,hH⟩ := h1 q hq hd hc hu
  let E := 2 * Real.pi * ((1-(8:ℝ)⁻¹)/2)^2 * ‖iteratedDeriv 8 H 0 / ((Nat.factorial 8) : ℂ)‖^2
  refine ⟨E, by dsimp [E]; positivity, ?_, ?_⟩
  · intro C hC hCD hs
    have hb := h2 q hq hd hc hu δ hδ hpos g H hg0 hga hg hH0 hHa hH C hC hCD hs
    have hy : max 0 (((1-(8:ℝ)⁻¹)/2)*C-(53/100:ℝ)*δ) ≤ ‖iteratedDeriv 8 H 0 / ((Nat.factorial 8) : ℂ)‖ :=
      max_le (norm_nonneg _) hb
    have hpi : (157/25:ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_d2]
    dsimp [E]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hpi (sq_nonneg _))
      (pow_le_pow_left₀ (le_max_left _ _) hy 2) (sq_nonneg _) (by positivity)
  · exact h3 q hq hd hc hu hm δ hδ hpos g H hg0 hga hg hH0 hHa hH

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
