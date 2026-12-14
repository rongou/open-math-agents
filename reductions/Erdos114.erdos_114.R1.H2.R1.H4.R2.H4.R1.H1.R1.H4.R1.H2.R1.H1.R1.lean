import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1
import Mathlib
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal Topology
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ q : ℂ[X], q.Monic → q.natDegree = n →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    ∃ g H : ℂ → ℂ, g 0 = 1 ∧ AnalyticOnNhd ℂ g (ball (0:ℂ) 1) ∧
    (∀ t ∈ ball (0:ℂ) 1, (q.scaleRoots t).eval (g t) = 1) ∧
    H 0 = 1 ∧ AnalyticOnNhd ℂ H (ball (0:ℂ) 1) ∧
    (∀ t ∈ ball (0:ℂ) 1, H t ^ 2 = g t - t * deriv g t)

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ q : ℂ[X], q.Monic → q.natDegree = n →
    (∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z‖ = 1) →
    ∀ δ : ℝ, δ = Metric.diam (q.eval '' {z | q.derivative.IsRoot z}) / 2 →
    δ ≤ 4/5 →
    ∃ c : ℂ, ‖c‖^2 + δ^2 = 1 ∧ ∀ z : ℂ, q.derivative.IsRoot z → ‖q.eval z-c‖ ≤ δ

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro a b
  exact ⟨a,b⟩
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
