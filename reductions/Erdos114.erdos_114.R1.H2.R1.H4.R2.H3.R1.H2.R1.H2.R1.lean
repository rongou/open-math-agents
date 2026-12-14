import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1
import Mathlib

/-! Split farthest-pair normalization from the compact shape estimate. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1
open Polynomial Metric Set

def H1 : Prop := ∀ u v : ℂ, (‖u‖ ≤ 1 ∧ ‖u-1‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ ‖v-1‖ ≤ 1 ∧ ‖u-v‖ ≤ 1 ∧
    (∃ b a : ℂ, ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ) ⊆ Set.range (fun t : ℝ => b+a*(t:ℂ))) ∧
    diam ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ) ≤ 5/6) →
    17/16*(diam ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ)/2)^(1/5:ℝ) <
    max (7/4*Real.sqrt ‖(-(2+2*(v-u)^2+(u+v-1)^2)/16 : ℂ)‖) (5/2*‖((u+v-1)*(1-(v-u)^2)/32 : ℂ)‖^(1/3:ℝ))

def H2 : Prop := ∀ p : ℂ[X], p.Monic → p.natDegree = 5 → p.coeff 4 = 0 →
    diam (p.eval '' {z : ℂ | p.derivative.IsRoot z}) = 2 →
    p.eval '' {z : ℂ | p.derivative.IsRoot z} ⊆ Set.range Complex.ofReal →
    ∃ (s : ℝ) (u v : ℂ), 0 < s ∧ (‖u‖ ≤ 1 ∧ ‖u-1‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ ‖v-1‖ ≤ 1 ∧ ‖u-v‖ ≤ 1 ∧
    (∃ b a : ℂ, ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ) ⊆ Set.range (fun t : ℝ => b+a*(t:ℂ))) ∧
    diam ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ) ≤ 5/6) ∧
    diam ({0, (-3+5*(u+v)-10*u*v)/12, u^3*(-3*u^2+5*(u+u*v)-10*v)/12, v^3*(-3*v^2+5*(v+v*u)-10*u)/12} : Set ℂ)/2 = (s⁻¹)^5 ∧
    ‖(-(2+2*(v-u)^2+(u+v-1)^2)/16 : ℂ)‖ = ‖3*p.coeff 3/10‖/s^2 ∧
    ‖((u+v-1)*(1-(v-u)^2)/32 : ℂ)‖ = ‖p.coeff 2/10‖/s^3

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 p hp hd hc hdiam hcol
  obtain ⟨s,u,v,hs,hdata,hdiam',hf,hg⟩ := h2 p hp hd hc hdiam hcol
  have shape := h1 u v hdata
  rw [hdiam',hf,hg] at shape
  have hr : ((s⁻¹)^5)^(1/5:ℝ)=s⁻¹ := by
    simpa only [Nat.cast_ofNat,one_div] using
      (Real.pow_rpow_inv_natCast (inv_nonneg.mpr hs.le) (by decide : (5:ℕ)≠0))
  rw [hr,Real.sqrt_div (by positivity : 0 ≤ ‖3*p.coeff 3/10‖),Real.sqrt_sq hs.le,
    Real.div_rpow (norm_nonneg _) (pow_nonneg hs.le _),
    show (s^3)^(1/3:ℝ)=s from by simpa only [Nat.cast_ofNat,one_div] using (Real.pow_rpow_inv_natCast hs.le (by decide : (3:ℕ) ≠ 0))] at shape
  rw [←mul_div_assoc, ←mul_div_assoc,max_div_div_right hs.le] at shape
  have h := (lt_div_iff₀ hs).mp shape
  rw [mul_assoc, inv_mul_cancel₀ hs.ne',mul_one] at h
  exact h

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1
