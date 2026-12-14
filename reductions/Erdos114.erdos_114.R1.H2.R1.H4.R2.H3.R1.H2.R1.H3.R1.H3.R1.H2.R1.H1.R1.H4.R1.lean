import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
open Set
noncomputable section
def H1 : Prop :=
  ∀ α ∈ Icc ((192:ℝ)*(Real.pi/512)) ((208:ℝ)*(Real.pi/512)), ∀ β ∈ Icc ((0:ℝ)*(Real.pi/512)) ((512:ℝ)*(Real.pi/512)), ∀ f ∈ Icc ((32768:ℝ)/65536) ((98304:ℝ)/65536), ∃ s : ℕ → Finset ℕ,
      (∀ j < 448, s j ⊆ Finset.range 256) ∧
      (∀ j < 448, ∀ i ∈ s j,
        let θ := (2*(i:ℝ)+1)*(Real.pi/512)
        let h := (2*(j:ℝ)+1-448)*(1/256)
        0 < Real.sin (5*θ+α)^2*Real.sin (2*θ+α+β)^2 +
          4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
          2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
          h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
          4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
          4*h^4*f*Real.cos (2*θ)-4*h^6) ∧
      25992 ≤ ∑ j ∈ Finset.range 448, (s j).card

def H2 : Prop :=
  ∀ α ∈ Icc ((208:ℝ)*(Real.pi/512)) ((224:ℝ)*(Real.pi/512)), ∀ β ∈ Icc ((0:ℝ)*(Real.pi/512)) ((512:ℝ)*(Real.pi/512)), ∀ f ∈ Icc ((32768:ℝ)/65536) ((98304:ℝ)/65536), ∃ s : ℕ → Finset ℕ,
      (∀ j < 448, s j ⊆ Finset.range 256) ∧
      (∀ j < 448, ∀ i ∈ s j,
        let θ := (2*(i:ℝ)+1)*(Real.pi/512)
        let h := (2*(j:ℝ)+1-448)*(1/256)
        0 < Real.sin (5*θ+α)^2*Real.sin (2*θ+α+β)^2 +
          4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
          2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
          h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
          4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
          4*h^4*f*Real.cos (2*θ)-4*h^6) ∧
      25992 ≤ ∑ j ∈ Finset.range 448, (s j).card

def H3 : Prop :=
  ∀ α ∈ Icc ((224:ℝ)*(Real.pi/512)) ((240:ℝ)*(Real.pi/512)), ∀ β ∈ Icc ((0:ℝ)*(Real.pi/512)) ((512:ℝ)*(Real.pi/512)), ∀ f ∈ Icc ((32768:ℝ)/65536) ((98304:ℝ)/65536), ∃ s : ℕ → Finset ℕ,
      (∀ j < 448, s j ⊆ Finset.range 256) ∧
      (∀ j < 448, ∀ i ∈ s j,
        let θ := (2*(i:ℝ)+1)*(Real.pi/512)
        let h := (2*(j:ℝ)+1-448)*(1/256)
        0 < Real.sin (5*θ+α)^2*Real.sin (2*θ+α+β)^2 +
          4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
          2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
          h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
          4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
          4*h^4*f*Real.cos (2*θ)-4*h^6) ∧
      25992 ≤ ∑ j ∈ Finset.range 448, (s j).card

def H4 : Prop :=
  ∀ α ∈ Icc ((240:ℝ)*(Real.pi/512)) ((256:ℝ)*(Real.pi/512)), ∀ β ∈ Icc ((0:ℝ)*(Real.pi/512)) ((512:ℝ)*(Real.pi/512)), ∀ f ∈ Icc ((32768:ℝ)/65536) ((98304:ℝ)/65536), ∃ s : ℕ → Finset ℕ,
      (∀ j < 448, s j ⊆ Finset.range 256) ∧
      (∀ j < 448, ∀ i ∈ s j,
        let θ := (2*(i:ℝ)+1)*(Real.pi/512)
        let h := (2*(j:ℝ)+1-448)*(1/256)
        0 < Real.sin (5*θ+α)^2*Real.sin (2*θ+α+β)^2 +
          4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
          2*h*f*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
          h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
          4*h^3*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
          4*h^4*f*Real.cos (2*θ)-4*h^6) ∧
      25992 ≤ ∑ j ∈ Finset.range 448, (s j).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 α ha β hb f hf hu
  have ha' : α ∈ Icc ((192:ℝ)*(Real.pi/512)) ((256:ℝ)*(Real.pi/512)) := by constructor <;> linarith only [ha.1,ha.2]
  have hb' : β ∈ Icc ((0:ℝ)*(Real.pi/512)) ((512:ℝ)*(Real.pi/512)) := by constructor <;> linarith only [hb.1,hb.2]
  have hf' : f ∈ Icc ((32768:ℝ)/65536) ((98304:ℝ)/65536) := by constructor <;> linarith only [hf,hu]
  by_cases hcut0 : α ≤ ((224:ℝ)*(Real.pi/512))
  · have hL0 : α ∈ Icc ((192:ℝ)*(Real.pi/512)) ((224:ℝ)*(Real.pi/512)) := ⟨ha'.1,hcut0⟩
    by_cases hcut1 : α ≤ ((208:ℝ)*(Real.pi/512))
    · have hL1 : α ∈ Icc ((192:ℝ)*(Real.pi/512)) ((208:ℝ)*(Real.pi/512)) := ⟨hL0.1,hcut1⟩
      simpa only [one_pow,one_mul,mul_one] using h1 α hL1 β hb' f hf'
    · have hR1 : α ∈ Icc ((208:ℝ)*(Real.pi/512)) ((224:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut1).le,hL0.2⟩
      simpa only [one_pow,one_mul,mul_one] using h2 α hR1 β hb' f hf'
  · have hR0 : α ∈ Icc ((224:ℝ)*(Real.pi/512)) ((256:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut0).le,ha'.2⟩
    by_cases hcut1 : α ≤ ((240:ℝ)*(Real.pi/512))
    · have hL1 : α ∈ Icc ((224:ℝ)*(Real.pi/512)) ((240:ℝ)*(Real.pi/512)) := ⟨hR0.1,hcut1⟩
      simpa only [one_pow,one_mul,mul_one] using h3 α hL1 β hb' f hf'
    · have hR1 : α ∈ Icc ((240:ℝ)*(Real.pi/512)) ((256:ℝ)*(Real.pi/512)) := ⟨(lt_of_not_ge hcut1).le,hR0.2⟩
      simpa only [one_pow,one_mul,mul_one] using h4 α hR1 β hb' f hf'
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
