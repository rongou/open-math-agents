import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1
open Set MeasureTheory
open scoped ENNReal
def H1 : Prop :=
  ∀ α ∈ Icc (0:ℝ) (Real.pi/2), ∀ β ∈ Icc (0:ℝ) Real.pi, ∀ f : ℝ, 0 ≤ f → f ≤ 1/2 → ENNReal.ofReal (36/17) < (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, if 0 < (1:ℝ)^2 * Real.sin (5*θ+α)^2 * Real.sin (2*θ+α+β)^2 +
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
      2*h*f*(1:ℝ)*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
      h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
      4*h^3*(1:ℝ)*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
      4*h^4*f*Real.cos (2*θ) - 4*h^6 then (1:ℝ≥0∞) else 0)

def H2 : Prop :=
  ∀ α ∈ Icc (0:ℝ) (Real.pi/2), ∀ β ∈ Icc (0:ℝ) Real.pi, ∀ f : ℝ, 1/2 < f → f < 13/9 → ENNReal.ofReal (36/17) < (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, if 0 < (1:ℝ)^2 * Real.sin (5*θ+α)^2 * Real.sin (2*θ+α+β)^2 +
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
      2*h*f*(1:ℝ)*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
      h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
      4*h^3*(1:ℝ)*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
      4*h^4*f*Real.cos (2*θ) - 4*h^6 then (1:ℝ≥0∞) else 0)

def H3 : Prop :=
  ∀ α ∈ Icc (0:ℝ) (Real.pi/2), ∀ β ∈ Icc (0:ℝ) Real.pi, ∀ f : ℝ, 13/9 ≤ f → ENNReal.ofReal (36/17) < (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, if 0 < (1:ℝ)^2 * Real.sin (5*θ+α)^2 * Real.sin (2*θ+α+β)^2 +
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
      2*h*f*(1:ℝ)*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
      h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
      4*h^3*(1:ℝ)*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
      4*h^4*f*Real.cos (2*θ) - 4*h^6 then (1:ℝ≥0∞) else 0)

def H4 : Prop :=
  ∀ α β : ℝ, ∃ a ∈ Icc (0:ℝ) (Real.pi/2), ∃ b ∈ Icc (0:ℝ) Real.pi, ∀ f : ℝ, (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, if 0 < (1:ℝ)^2 * Real.sin (5*θ+α)^2 * Real.sin (2*θ+α+β)^2 +
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
      2*h*f*(1:ℝ)*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
      h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
      4*h^3*(1:ℝ)*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
      4*h^4*f*Real.cos (2*θ) - 4*h^6 then (1:ℝ≥0∞) else 0) = (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, if 0 < (1:ℝ)^2 * Real.sin (5*θ+a)^2 * Real.sin (2*θ+a+b)^2 +
      4/27*f^3*Real.sin (5*θ+a)*Real.sin (3*θ+a)^3 +
      2*h*f*(1:ℝ)*Real.sin (2*θ)*Real.sin (5*θ+a)*Real.sin (2*θ+a+b) +
      h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+a)^2) +
      4*h^3*(1:ℝ)*Real.cos (5*θ+a)*Real.sin (2*θ+a+b) +
      4*h^4*f*Real.cos (2*θ) - 4*h^6 then (1:ℝ≥0∞) else 0)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 hs α β f hf
  dsimp only
  obtain ⟨a,ha,b,hb,he⟩ := hs α β
  rw [he f]
  by_cases low : f ≤ 1/2
  · exact h1 a ha b hb f hf low
  by_cases high : 13/9 ≤ f
  · exact h3 a ha b hb f high
  · exact h2 a ha b hb f (lt_of_not_ge low) (lt_of_not_ge high)
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1
