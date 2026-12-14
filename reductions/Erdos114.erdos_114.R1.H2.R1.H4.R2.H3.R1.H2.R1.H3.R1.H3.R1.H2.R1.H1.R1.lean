import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
open Set MeasureTheory
open scoped ENNReal
def H1 : Prop :=
  ∀ α ∈ Icc ((0:ℝ)*(Real.pi/8)) ((1:ℝ)*(Real.pi/8)), ∀ β ∈ Icc (0:ℝ) Real.pi, ∀ f : ℝ, 1/2 < f → f < 13/9 → ∃ s : ℕ → Finset ℕ, (∀ j < 448, s j ⊆ Finset.range 256) ∧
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
  ∀ α ∈ Icc ((1:ℝ)*(Real.pi/8)) ((2:ℝ)*(Real.pi/8)), ∀ β ∈ Icc (0:ℝ) Real.pi, ∀ f : ℝ, 1/2 < f → f < 13/9 → ∃ s : ℕ → Finset ℕ, (∀ j < 448, s j ⊆ Finset.range 256) ∧
    (∀ j < 448, ∀ i ∈ s j, let θ := (2*(i:ℝ)+1)*(Real.pi/512)
      let h := (2*(j:ℝ)+1-448)*(1/256)
      0 < (1:ℝ)^2 * Real.sin (5*θ+α)^2 * Real.sin (2*θ+α+β)^2 +
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
      2*h*f*(1:ℝ)*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
      h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
      4*h^3*(1:ℝ)*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
      4*h^4*f*Real.cos (2*θ) - 4*h^6) ∧
    25992 ≤ ∑ j ∈ Finset.range 448, (s j).card

def H3 : Prop :=
  ∀ α ∈ Icc ((2:ℝ)*(Real.pi/8)) ((3:ℝ)*(Real.pi/8)), ∀ β ∈ Icc (0:ℝ) Real.pi, ∀ f : ℝ, 1/2 < f → f < 13/9 → ∃ s : ℕ → Finset ℕ, (∀ j < 448, s j ⊆ Finset.range 256) ∧
    (∀ j < 448, ∀ i ∈ s j, let θ := (2*(i:ℝ)+1)*(Real.pi/512)
      let h := (2*(j:ℝ)+1-448)*(1/256)
      0 < (1:ℝ)^2 * Real.sin (5*θ+α)^2 * Real.sin (2*θ+α+β)^2 +
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
      2*h*f*(1:ℝ)*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
      h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
      4*h^3*(1:ℝ)*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
      4*h^4*f*Real.cos (2*θ) - 4*h^6) ∧
    25992 ≤ ∑ j ∈ Finset.range 448, (s j).card

def H4 : Prop :=
  ∀ α ∈ Icc ((3:ℝ)*(Real.pi/8)) ((4:ℝ)*(Real.pi/8)), ∀ β ∈ Icc (0:ℝ) Real.pi, ∀ f : ℝ, 1/2 < f → f < 13/9 → ∃ s : ℕ → Finset ℕ, (∀ j < 448, s j ⊆ Finset.range 256) ∧
    (∀ j < 448, ∀ i ∈ s j, let θ := (2*(i:ℝ)+1)*(Real.pi/512)
      let h := (2*(j:ℝ)+1-448)*(1/256)
      0 < (1:ℝ)^2 * Real.sin (5*θ+α)^2 * Real.sin (2*θ+α+β)^2 +
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
      2*h*f*(1:ℝ)*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
      h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
      4*h^3*(1:ℝ)*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
      4*h^4*f*Real.cos (2*θ) - 4*h^6) ∧
    25992 ≤ ∑ j ∈ Finset.range 448, (s j).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 α ha β hb f hf hu
  by_cases b1 : α ≤ Real.pi/8
  · exact h1 α ⟨by simpa using ha.1,by simpa using b1⟩ β hb f hf hu
  by_cases b2 : α ≤ 2*(Real.pi/8)
  · exact h2 α ⟨by linarith, b2⟩ β hb f hf hu
  by_cases b3 : α ≤ 3*(Real.pi/8)
  · exact h3 α ⟨by linarith,b3⟩ β hb f hf hu
  · exact h4 α ⟨by linarith,by linarith only [ha.2]⟩ β hb f hf hu
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
