import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Partition the integer certificate chart into closed rectangular subdomains. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Metric Set

def H1 : Prop :=
  ∀ u v : ℂ, (‖u‖ ≤ 1 ∧ ‖u-1‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ ‖v-1‖ ≤ 1 ∧ ‖u-v‖ ≤ 1 ∧
    (∃ b a : ℂ, ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ) ⊆ Set.range (fun t : ℝ => b+a*(t:ℂ))) ∧
    diam ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ) ≤ 5/6) → u.re ≤ v.re → u.re + v.re ≤ 1 → 0 ≤ u.im →
    ((0:ℝ) ≤ 1024*u.re ∧ 1024*u.re ≤ 1024 ∧ (0:ℝ) ≤ 1024*u.im ∧ 1024*u.im ≤ 1024 ∧ (0:ℝ) ≤ 1024*v.re ∧ 1024*v.re ≤ 1024 ∧ (-1024:ℝ) ≤ 1024*v.im ∧ 1024*v.im ≤ 0) → 17/16*(diam ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ)/2)^(1/5:ℝ) <
    max (7/4*Real.sqrt ‖(-(2+2*(v-u)^2+(u+v-1)^2)/16 : ℂ)‖) (5/2*‖((u+v-1)*(1-(v-u)^2)/32 : ℂ)‖^(1/3:ℝ))

def H2 : Prop :=
  ∀ u v : ℂ, (‖u‖ ≤ 1 ∧ ‖u-1‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ ‖v-1‖ ≤ 1 ∧ ‖u-v‖ ≤ 1 ∧
    (∃ b a : ℂ, ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ) ⊆ Set.range (fun t : ℝ => b+a*(t:ℂ))) ∧
    diam ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ) ≤ 5/6) → u.re ≤ v.re → u.re + v.re ≤ 1 → 0 ≤ u.im →
    ((0:ℝ) ≤ 1024*u.re ∧ 1024*u.re ≤ 512 ∧ (0:ℝ) ≤ 1024*u.im ∧ 1024*u.im ≤ 512 ∧ (0:ℝ) ≤ 1024*v.re ∧ 1024*v.re ≤ 1024 ∧ (0:ℝ) ≤ 1024*v.im ∧ 1024*v.im ≤ 1024) → 17/16*(diam ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ)/2)^(1/5:ℝ) <
    max (7/4*Real.sqrt ‖(-(2+2*(v-u)^2+(u+v-1)^2)/16 : ℂ)‖) (5/2*‖((u+v-1)*(1-(v-u)^2)/32 : ℂ)‖^(1/3:ℝ))

def H3 : Prop :=
  ∀ u v : ℂ, (‖u‖ ≤ 1 ∧ ‖u-1‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ ‖v-1‖ ≤ 1 ∧ ‖u-v‖ ≤ 1 ∧
    (∃ b a : ℂ, ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ) ⊆ Set.range (fun t : ℝ => b+a*(t:ℂ))) ∧
    diam ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ) ≤ 5/6) → u.re ≤ v.re → u.re + v.re ≤ 1 → 0 ≤ u.im →
    ((0:ℝ) ≤ 1024*u.re ∧ 1024*u.re ≤ 512 ∧ (512:ℝ) ≤ 1024*u.im ∧ 1024*u.im ≤ 1024 ∧ (0:ℝ) ≤ 1024*v.re ∧ 1024*v.re ≤ 1024 ∧ (0:ℝ) ≤ 1024*v.im ∧ 1024*v.im ≤ 1024) → 17/16*(diam ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ)/2)^(1/5:ℝ) <
    max (7/4*Real.sqrt ‖(-(2+2*(v-u)^2+(u+v-1)^2)/16 : ℂ)‖) (5/2*‖((u+v-1)*(1-(v-u)^2)/32 : ℂ)‖^(1/3:ℝ))

def H4 : Prop :=
  ∀ u v : ℂ, (‖u‖ ≤ 1 ∧ ‖u-1‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ ‖v-1‖ ≤ 1 ∧ ‖u-v‖ ≤ 1 ∧
    (∃ b a : ℂ, ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ) ⊆ Set.range (fun t : ℝ => b+a*(t:ℂ))) ∧
    diam ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ) ≤ 5/6) → u.re ≤ v.re → u.re + v.re ≤ 1 → 0 ≤ u.im →
    ((512:ℝ) ≤ 1024*u.re ∧ 1024*u.re ≤ 1024 ∧ (0:ℝ) ≤ 1024*u.im ∧ 1024*u.im ≤ 1024 ∧ (0:ℝ) ≤ 1024*v.re ∧ 1024*v.re ≤ 1024 ∧ (0:ℝ) ≤ 1024*v.im ∧ 1024*v.im ≤ 1024) → 17/16*(diam ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ)/2)^(1/5:ℝ) <
    max (7/4*Real.sqrt ‖(-(2+2*(v-u)^2+(u+v-1)^2)/16 : ℂ)‖) (5/2*‖((u+v-1)*(1-(v-u)^2)/32 : ℂ)‖^(1/3:ℝ))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 u v hdata ho hsum hi
  have ur := abs_le.mp ((Complex.abs_re_le_norm u).trans hdata.1)
  have ul := abs_le.mp ((Complex.abs_re_le_norm (u-1)).trans hdata.2.1)
  have vr := abs_le.mp ((Complex.abs_re_le_norm v).trans hdata.2.2.1)
  have vl := abs_le.mp ((Complex.abs_re_le_norm (v-1)).trans hdata.2.2.2.1)
  have ui := abs_le.mp ((Complex.abs_im_le_norm u).trans hdata.1)
  have vi := abs_le.mp ((Complex.abs_im_le_norm v).trans hdata.2.2.1)
  simp only [Complex.sub_re,Complex.one_re] at ul vl
  obtain ⟨urlo,urhi⟩ := ur
  obtain ⟨ullo,ulhi⟩ := ul
  obtain ⟨vrlo,vrhi⟩ := vr
  obtain ⟨vllo,vlhi⟩ := vl
  obtain ⟨uilo,uihi⟩ := ui
  obtain ⟨vilo,vihi⟩ := vi
  have hb : (0:ℝ) ≤ 1024*u.re ∧ 1024*u.re ≤ 1024 ∧ (0:ℝ) ≤ 1024*u.im ∧ 1024*u.im ≤ 1024 ∧ (0:ℝ) ≤ 1024*v.re ∧ 1024*v.re ≤ 1024 ∧ (-1024:ℝ) ≤ 1024*v.im ∧ 1024*v.im ≤ 1024 := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  rcases hb with ⟨ur0,ur1,ui0,ui1,vr0,vr1,vi0,vi1⟩
  by_cases hc3_0 : 1024*v.im ≤ (0:ℝ)
  ·
    apply h1 u v hdata ho hsum hi
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
  ·
    by_cases hc0_512 : 1024*u.re ≤ (512:ℝ)
    ·
      by_cases hc1_512 : 1024*u.im ≤ (512:ℝ)
      ·
        apply h2 u v hdata ho hsum hi
        refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
      ·
        apply h3 u v hdata ho hsum hi
        refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith
    ·
      apply h4 u v hdata ho hsum hi
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
