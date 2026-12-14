import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
open Set MeasureTheory
open scoped ENNReal
def H1 : Prop :=
  ∀ α ∈ Icc (0:ℝ) (Real.pi/2), ENNReal.ofReal (147058/512*(Real.pi/512)) ≤ (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h in Ioi (0:ℝ),
      (if 0 < 4/27*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
        h^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
        4*h^4*Real.cos (2*θ)-4*h^6 then (1:ℝ≥0∞) else 0) +
      (if 3*h^2 < Real.sin (5*θ+α)*Real.sin (3*θ+α) then (1:ℝ≥0∞) else 0))

def H2 : Prop :=
  (∀ α ∈ Icc (0:ℝ) (Real.pi/2), ENNReal.ofReal (147058/512*(Real.pi/512)) ≤ (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h in Ioi (0:ℝ),
      (if 0 < 4/27*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
        h^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
        4*h^4*Real.cos (2*θ)-4*h^6 then (1:ℝ≥0∞) else 0) +
      (if 3*h^2 < Real.sin (5*θ+α)*Real.sin (3*θ+α) then (1:ℝ≥0∞) else 0))) → ∀ α β g : ℝ, 0 ≤ g → let f : ℝ := 1
    ENNReal.ofReal (17623/10000) < (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, if 0 < g^2 * Real.sin (5*θ+α)^2 * Real.sin (2*θ+α+β)^2 +
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
      2*h*f*g*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
      h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
      4*h^3*g*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
      4*h^4*f*Real.cos (2*θ) - 4*h^6 then (1:ℝ≥0∞) else 0)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2
  exact h2 h1
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
