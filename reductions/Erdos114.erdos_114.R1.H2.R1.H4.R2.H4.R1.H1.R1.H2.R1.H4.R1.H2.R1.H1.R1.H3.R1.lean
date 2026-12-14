import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/-! Separate the line and energy estimates from the selected coefficient mass. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal

def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 9 → F.coeff (9-1) = 0 →
    Metric.diam (F.eval '' {z | F.derivative.IsRoot z}) = 2 →
    ∀ w u : ℂ, ‖u‖ = 1 →
      F.eval '' {z | F.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
      (41/50:ℝ) < limUnder atTop (fun R : ℝ => 2*(9:ℝ)*R -
        (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^9)) (R^9)))).toReal)

def H2 : Prop :=
  (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (9 : ℝ))) / Real.Gamma ((1 - 1 / (9 : ℝ)) / 2) ^ 2)/(2*Real.pi)-1 ≤ (2443/1000:ℝ)

def H3 : Prop :=
  (∀ F : ℂ[X], F.Monic → F.natDegree = 9 → F.coeff (9-1) = 0 →
    Metric.diam (F.eval '' {z | F.derivative.IsRoot z}) = 2 →
    ∀ w u : ℂ, ‖u‖ = 1 →
      F.eval '' {z | F.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
      (41/50:ℝ) < limUnder atTop (fun R : ℝ => 2*(9:ℝ)*R -
        (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^9)) (R^9)))).toReal)) →
    ((2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (9 : ℝ))) / Real.Gamma ((1 - 1 / (9 : ℝ)) / 2) ^ 2)/(2*Real.pi)-1 ≤ (2443/1000:ℝ)) →
    ∀ q : ℂ[X], q.Monic → q.natDegree = 9 → q.coeff (9-1) = 0 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    (∀ r : ℂ[X], r.Monic → r.natDegree = 9 → Erdos114.lemniscateLength r ≤ Erdos114.lemniscateLength q) →
    ∀ δ : ℝ, δ = Metric.diam (q.eval '' {z | q.derivative.IsRoot z}) / 2 → 0 < δ →
    ∀ g H : ℂ → ℂ, g 0 = 1 → AnalyticOnNhd ℂ g (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, ∑ k ∈ Finset.range (9+1),
      q.coeff k * t^(9-k) * (g t)^k = 1) →
    H 0 = 1 → AnalyticOnNhd ℂ H (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t) →
    Erdos114.lemniscateLength q + ENNReal.ofReal (2*Real.pi*((∑ k ∈ Finset.range 8, ((ascPochhammer ℝ (k+1)).eval (-((1-(9:ℝ)⁻¹)/2)) / ((k+1).factorial:ℝ))^2) + ((1-(9:ℝ)⁻¹)/2)^2/(2443/1000:ℝ))*‖iteratedDeriv 9 H 0 / ((Nat.factorial 9) : ℂ)‖^2) +
      ENNReal.ofReal ((41/50:ℝ)*δ^(9:ℝ)⁻¹*(1)) ≤
        ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (9 : ℝ))) / Real.Gamma ((1 - 1 / (9 : ℝ)) / 2) ^ 2)

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro hl he hm q hq hd hc hu hmax δ hδ hpos g H hg0 hga hg hH0 hHa hH
  have hh := hm hl he q hq hd hc hu hmax δ hδ hpos g H hg0 hga hg hH0 hHa hH
  have hw : (61/40:ℝ)*((1-(9:ℝ)⁻¹)/2)^2 ≤ ((∑ k ∈ Finset.range 8, ((ascPochhammer ℝ (k+1)).eval (-((1-(9:ℝ)⁻¹)/2)) / ((k+1).factorial:ℝ))^2) + ((1-(9:ℝ)⁻¹)/2)^2/(2443/1000:ℝ)) := by
    norm_num [Finset.sum_range_succ, ascPochhammer_succ_eval, Nat.factorial_succ]
  have hy : 0 ≤ ‖iteratedDeriv 9 H 0 / ((Nat.factorial 9) : ℂ)‖^2 := sq_nonneg _
  have hw' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw Real.two_pi_pos.le) hy
  apply le_trans ?_ hh
  apply add_le_add_left
  apply add_le_add_right
  apply ENNReal.ofReal_le_ofReal
  linarith only [hw']

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
