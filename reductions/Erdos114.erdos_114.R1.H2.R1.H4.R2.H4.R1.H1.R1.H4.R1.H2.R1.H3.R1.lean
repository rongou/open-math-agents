import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1
import Mathlib
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1
open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal Topology
def H1 : Prop :=
  ∀ (q : ℂ[X]), q.Monic → q.natDegree = 8 → q.coeff (8-1) = 0 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    ∀ (c : ℂ) (δ : ℝ), 0 < δ → δ ≤ 4/5 → ‖c‖^2 + δ^2 = 1 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z-c‖ ≤ δ) →
    ∀ g H : ℂ → ℂ, g 0 = 1 → AnalyticOnNhd ℂ g (ball (0:ℂ) 1) →
    (∀ t ∈ ball (0:ℂ) 1, (q.scaleRoots t).eval (g t) = 1) →
    H 0 = 1 → AnalyticOnNhd ℂ H (ball (0:ℂ) 1) →
    (∀ t ∈ ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t) →
    ((1-(8:ℝ)⁻¹)/2)*‖c‖-(53/100:ℝ)*δ ≤ ‖iteratedDeriv 8 H 0/((8:ℕ).factorial:ℂ)‖

def H2 : Prop :=
  ∀ (q : ℂ[X]), q.Monic → q.natDegree = 9 → q.coeff (9-1) = 0 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    ∀ (c : ℂ) (δ : ℝ), 0 < δ → δ ≤ 4/5 → ‖c‖^2 + δ^2 = 1 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z-c‖ ≤ δ) →
    ∀ g H : ℂ → ℂ, g 0 = 1 → AnalyticOnNhd ℂ g (ball (0:ℂ) 1) →
    (∀ t ∈ ball (0:ℂ) 1, (q.scaleRoots t).eval (g t) = 1) →
    H 0 = 1 → AnalyticOnNhd ℂ H (ball (0:ℂ) 1) →
    (∀ t ∈ ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t) →
    ((1-(9:ℝ)⁻¹)/2)*‖c‖-(28/25:ℝ)*δ ≤ ‖iteratedDeriv 9 H 0/((9:ℕ).factorial:ℂ)‖

def H3 : Prop :=
  ∀ (q : ℂ[X]), q.Monic → q.natDegree = 10 → q.coeff (10-1) = 0 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    ∀ (c : ℂ) (δ : ℝ), 0 < δ → δ ≤ 4/5 → ‖c‖^2 + δ^2 = 1 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z-c‖ ≤ δ) →
    ∀ g H : ℂ → ℂ, g 0 = 1 → AnalyticOnNhd ℂ g (ball (0:ℂ) 1) →
    (∀ t ∈ ball (0:ℂ) 1, (q.scaleRoots t).eval (g t) = 1) →
    H 0 = 1 → AnalyticOnNhd ℂ H (ball (0:ℂ) 1) →
    (∀ t ∈ ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t) →
    ∀ B : ℝ, (∀ r : ℂ[X], r.Monic → r.natDegree = 10 → Erdos114.lemniscateLength r ≤ ENNReal.ofReal B) →
    B/(2*Real.pi)-1 ≤ (166102379/100000000:ℝ)^2 →
    ((1-(10:ℝ)⁻¹)/2)*‖c‖-(166102379/100000000:ℝ)*δ ≤ ‖iteratedDeriv 10 H 0/((10:ℕ).factorial:ℂ)‖

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1.H3 := by
  intro h1 h2 h3 n hn h10 q hq hd hc hu c δ hpos hs hcsq hball g H hg0 hga hg hH0 hHa hH B hU he
  interval_cases n
  · simpa using h1 q hq hd hc hu c δ hpos hs hcsq hball g H hg0 hga hg hH0 hHa hH
  · simpa using h2 q hq hd hc hu c δ hpos hs hcsq hball g H hg0 hga hg hH0 hHa hH
  · exact h3 q hq hd hc hu c δ hpos hs hcsq hball g H hg0 hga hg hH0 hHa hH B hU (by simpa using he rfl)
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1
