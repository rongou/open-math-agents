import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
open Set MeasureTheory
open scoped ENNReal
def H1 : Prop :=
  ∀ α ∈ Icc (0:ℝ) (Real.pi/2), ∀ β ∈ Icc (0:ℝ) Real.pi, ∀ f : ℝ, 1/2 < f → f < 13/9 → ∃ s : ℕ → Finset ℕ, (∀ j < 448, s j ⊆ Finset.range 256) ∧
    (∀ j < 448, ∀ i ∈ s j, let θ := (2*(i:ℝ)+1)*(Real.pi/512)
      let h := (2*(j:ℝ)+1-448)*(1/256)
      0 < (1:ℝ)^2 * Real.sin (5*θ+α)^2 * Real.sin (2*θ+α+β)^2 +
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
      2*h*f*(1:ℝ)*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
      h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
      4*h^3*(1:ℝ)*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
      4*h^4*f*Real.cos (2*θ) - 4*h^6) ∧
    25992 ≤ ∑ j ∈ Finset.range 448, (s j).card

def H2 : Prop :=
  ∀ α β f : ℝ, ∀ s : ℕ → Finset ℕ, ((∀ j < 448, s j ⊆ Finset.range 256) ∧
    (∀ j < 448, ∀ i ∈ s j, let θ := (2*(i:ℝ)+1)*(Real.pi/512)
      let h := (2*(j:ℝ)+1-448)*(1/256)
      0 < (1:ℝ)^2 * Real.sin (5*θ+α)^2 * Real.sin (2*θ+α+β)^2 +
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
      2*h*f*(1:ℝ)*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
      h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
      4*h^3*(1:ℝ)*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
      4*h^4*f*Real.cos (2*θ) - 4*h^6) ∧
    25992 ≤ ∑ j ∈ Finset.range 448, (s j).card) → ENNReal.ofReal (36/17) < (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, if 0 < (1:ℝ)^2 * Real.sin (5*θ+α)^2 * Real.sin (2*θ+α+β)^2 +
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
      2*h*f*(1:ℝ)*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
      h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
      4*h^3*(1:ℝ)*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
      4*h^4*f*Real.cos (2*θ) - 4*h^6 then (1:ℝ≥0∞) else 0)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 α ha β hb f hl hu
  obtain ⟨s,hs⟩ := h1 α ha β hb f hl hu
  exact h2 α β f s hs
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
