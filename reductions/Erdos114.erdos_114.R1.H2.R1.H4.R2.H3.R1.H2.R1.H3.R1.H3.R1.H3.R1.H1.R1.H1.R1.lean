import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
open Set MeasureTheory
open scoped ENNReal
def H1 : Prop :=
  ∀ α : ℝ, (0:ℝ)*(Real.pi/256) ≤ α → α ≤ (32:ℝ)*(Real.pi/256) → ENNReal.ofReal (147058/512*(Real.pi/512)) ≤ (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h in Ioi (0:ℝ),
      (if 0 < 4/27*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
        h^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
        4*h^4*Real.cos (2*θ)-4*h^6 then (1:ℝ≥0∞) else 0) +
      (if 3*h^2 < Real.sin (5*θ+α)*Real.sin (3*θ+α) then (1:ℝ≥0∞) else 0))

def H2 : Prop :=
  ∀ α : ℝ, (32:ℝ)*(Real.pi/256) ≤ α → α ≤ (64:ℝ)*(Real.pi/256) → ENNReal.ofReal (147058/512*(Real.pi/512)) ≤ (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h in Ioi (0:ℝ),
      (if 0 < 4/27*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
        h^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
        4*h^4*Real.cos (2*θ)-4*h^6 then (1:ℝ≥0∞) else 0) +
      (if 3*h^2 < Real.sin (5*θ+α)*Real.sin (3*θ+α) then (1:ℝ≥0∞) else 0))

def H3 : Prop :=
  ∀ α : ℝ, (64:ℝ)*(Real.pi/256) ≤ α → α ≤ (96:ℝ)*(Real.pi/256) → ENNReal.ofReal (147058/512*(Real.pi/512)) ≤ (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h in Ioi (0:ℝ),
      (if 0 < 4/27*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
        h^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
        4*h^4*Real.cos (2*θ)-4*h^6 then (1:ℝ≥0∞) else 0) +
      (if 3*h^2 < Real.sin (5*θ+α)*Real.sin (3*θ+α) then (1:ℝ≥0∞) else 0))

def H4 : Prop :=
  ∀ α : ℝ, (96:ℝ)*(Real.pi/256) ≤ α → α ≤ (128:ℝ)*(Real.pi/256) → ENNReal.ofReal (147058/512*(Real.pi/512)) ≤ (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h in Ioi (0:ℝ),
      (if 0 < 4/27*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
        h^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
        4*h^4*Real.cos (2*θ)-4*h^6 then (1:ℝ≥0∞) else 0) +
      (if 3*h^2 < Real.sin (5*θ+α)*Real.sin (3*θ+α) then (1:ℝ≥0∞) else 0))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 α ha
  obtain ⟨hl,hu⟩ := ha
  by_cases h1p : α ≤ (32:ℝ)*(Real.pi/256)
  · exact h1 α (by linarith) h1p
  ·
    by_cases h2p : α ≤ (64:ℝ)*(Real.pi/256)
    · exact h2 α (by linarith) h2p
    ·
      by_cases h3p : α ≤ (96:ℝ)*(Real.pi/256)
      · exact h3 α (by linarith) h3p
      ·
        exact h4 α (by linarith) (by linarith)

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
