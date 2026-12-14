import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Separate the canonical shape chart from its symmetry transfer. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1_H1_R1
open Metric Set

def H1 : Prop :=
  ∀ u v : ℂ, (‖u‖ ≤ 1 ∧ ‖u-1‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ ‖v-1‖ ≤ 1 ∧ ‖u-v‖ ≤ 1 ∧
    (∃ b a : ℂ, ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ) ⊆ Set.range (fun t : ℝ => b+a*(t:ℂ))) ∧
    diam ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ) ≤ 5/6) → u.re ≤ v.re → u.re + v.re ≤ 1 → 0 ≤ u.im →
    17/16*(diam ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ)/2)^(1/5:ℝ) <
    max (7/4*Real.sqrt ‖(-(2+2*(v-u)^2+(u+v-1)^2)/16 : ℂ)‖) (5/2*‖((u+v-1)*(1-(v-u)^2)/32 : ℂ)‖^(1/3:ℝ))

def H2 : Prop :=
  (∀ u v : ℂ, (‖u‖ ≤ 1 ∧ ‖u-1‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ ‖v-1‖ ≤ 1 ∧ ‖u-v‖ ≤ 1 ∧
    (∃ b a : ℂ, ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ) ⊆ Set.range (fun t : ℝ => b+a*(t:ℂ))) ∧
    diam ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ) ≤ 5/6) → u.re ≤ v.re → u.re + v.re ≤ 1 → 0 ≤ u.im →
    17/16*(diam ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ)/2)^(1/5:ℝ) <
    max (7/4*Real.sqrt ‖(-(2+2*(v-u)^2+(u+v-1)^2)/16 : ℂ)‖) (5/2*‖((u+v-1)*(1-(v-u)^2)/32 : ℂ)‖^(1/3:ℝ))) → ∀ u v : ℂ, (‖u‖ ≤ 1 ∧ ‖u-1‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ ‖v-1‖ ≤ 1 ∧ ‖u-v‖ ≤ 1 ∧
    (∃ b a : ℂ, ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ) ⊆ Set.range (fun t : ℝ => b+a*(t:ℂ))) ∧
    diam ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ) ≤ 5/6) →
    17/16*(diam ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ)/2)^(1/5:ℝ) <
    max (7/4*Real.sqrt ‖(-(2+2*(v-u)^2+(u+v-1)^2)/16 : ℂ)‖) (5/2*‖((u+v-1)*(1-(v-u)^2)/32 : ℂ)‖^(1/3:ℝ))

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2
  exact h2 h1

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1_H1_R1
