import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1
import Mathlib
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal Topology InnerProductSpace
def H1 : Prop :=
  ∀ p : ℂ[X], p.Monic → p.natDegree = 9 → p.coeff (9-1) = 0 →
    ∀ u : ℂ, ‖u‖ = 1 → (∀ z, p.derivative.IsRoot z → ‖p.eval z‖ ≤ 1) →
    (∀ z, p.derivative.IsRoot z → -(10/27:ℝ) ≤ ⟪p.eval z,u⟫_ℝ) →
    ∀ g H : ℂ → ℂ, g 0 = 1 → AnalyticOnNhd ℂ g (ball (0:ℂ) 1) →
    (∀ t ∈ ball (0:ℂ) 1, (p.scaleRoots t).eval (g t) = 1) →
    H 0 = 1 → deriv H 0 = 0 → AnalyticOnNhd ℂ H (ball (0:ℂ) 1) →
    (∀ t ∈ ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t) →
    -(292/243:ℝ) ≤ ⟪iteratedDeriv 9 H 0/((9:ℕ).factorial:ℂ),u⟫_ℝ
def H2 : Prop :=
  (∀ p : ℂ[X], p.Monic → p.natDegree = 9 → p.coeff (9-1) = 0 →
    ∀ u : ℂ, ‖u‖ = 1 → (∀ z, p.derivative.IsRoot z → ‖p.eval z‖ ≤ 1) →
    (∀ z, p.derivative.IsRoot z → -(10/27:ℝ) ≤ ⟪p.eval z,u⟫_ℝ) →
    ∀ g H : ℂ → ℂ, g 0 = 1 → AnalyticOnNhd ℂ g (ball (0:ℂ) 1) →
    (∀ t ∈ ball (0:ℂ) 1, (p.scaleRoots t).eval (g t) = 1) →
    H 0 = 1 → deriv H 0 = 0 → AnalyticOnNhd ℂ H (ball (0:ℂ) 1) →
    (∀ t ∈ ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t) →
    -(292/243:ℝ) ≤ ⟪iteratedDeriv 9 H 0/((9:ℕ).factorial:ℂ),u⟫_ℝ) →
  ∀ (q : ℂ[X]), q.Monic → q.natDegree = 9 → q.coeff (9-1) = 0 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    ∀ (c : ℂ) (δ : ℝ), 0 < δ → δ ≤ 4/5 → ‖c‖^2 + δ^2 = 1 →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z-c‖ ≤ δ) →
    ∀ g H : ℂ → ℂ, g 0 = 1 → AnalyticOnNhd ℂ g (ball (0:ℂ) 1) →
    (∀ t ∈ ball (0:ℂ) 1, (q.scaleRoots t).eval (g t) = 1) →
    H 0 = 1 → AnalyticOnNhd ℂ H (ball (0:ℂ) 1) →
    (∀ t ∈ ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t) →
    ((1-(9:ℝ)⁻¹)/2)*‖c‖-(28/25:ℝ)*δ ≤ ‖iteratedDeriv 9 H 0/((9:ℕ).factorial:ℂ)‖
theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2
  exact h2 h1
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1
