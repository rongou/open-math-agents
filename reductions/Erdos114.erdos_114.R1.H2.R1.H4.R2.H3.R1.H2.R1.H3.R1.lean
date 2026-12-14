import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1
import Mathlib

/-! Separate cubic-discriminant transfer from two normalized phase area certificates. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1
open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal

def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 5 → F.coeff 4 = 0 →
    let A : ℂ := 3 * F.coeff 3 / 10
    let B : ℂ := F.coeff 2 / 10
    let α := 5 * (A.arg/2)
    let β := B.arg - 3 * (A.arg/2)
    let f : ℝ := ‖A‖
    let g : ℝ := ‖B‖
    (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, if 0 < g^2 * Real.sin (5*θ+α)^2 * Real.sin (2*θ+α+β)^2 +
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
      2*h*f*g*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
      h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
      4*h^3*g*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
      4*h^4*f*Real.cos (2*θ) - 4*h^6 then (1:ℝ≥0∞) else 0) ≤ ENNReal.ofReal (limUnder atTop (fun R : ℝ => 2 * (5 : ℝ) * R - (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 5)) (R ^ 5)))).toReal))

def H2 : Prop :=
  ∀ α β g : ℝ, 0 ≤ g → let f : ℝ := 1
    ENNReal.ofReal (17623/10000) < (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, if 0 < g^2 * Real.sin (5*θ+α)^2 * Real.sin (2*θ+α+β)^2 +
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
      2*h*f*g*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
      h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
      4*h^3*g*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
      4*h^4*f*Real.cos (2*θ) - 4*h^6 then (1:ℝ≥0∞) else 0)

def H3 : Prop :=
  ∀ α β f : ℝ, 0 ≤ f → let g : ℝ := 1
    ENNReal.ofReal (36/17) < (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, if 0 < g^2 * Real.sin (5*θ+α)^2 * Real.sin (2*θ+α+β)^2 +
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
      2*h*f*g*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
      h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
      4*h^3*g*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
      4*h^4*f*Real.cos (2*θ) - 4*h^6 then (1:ℝ≥0∞) else 0)

theorem positive_mul_integral (f : ℝ → ℝ≥0∞) (r : ℝ) (hr : 0 < r) :
    (∫⁻ x : ℝ, f (r * x)) = ENNReal.ofReal r⁻¹ * ∫⁻ x : ℝ, f x := by
  have hh := (Homeomorph.mulLeft₀ r hr.ne').toMeasurableEquiv.measurableEmbedding.lintegral_map
    (μ := (volume : Measure ℝ)) f
  change (∫⁻ x, f x ∂Measure.map (fun x : ℝ => r * x) volume) =
    ∫⁻ x : ℝ, f (r * x) at hh
  rw [Real.map_volume_mul_left hr.ne', lintegral_smul_measure, abs_of_pos (inv_pos.mpr hr)] at hh
  exact hh.symm

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 F hp hd hc hpos
  let A : ℂ := 3 * F.coeff 3 / 10
  let B : ℂ := F.coeff 2 / 10
  let α := 5 * (A.arg/2)
  let β := B.arg - 3 * (A.arg/2)
  let T (f g θ h : ℝ) : ℝ := g^2 * Real.sin (5*θ+α)^2 * Real.sin (2*θ+α+β)^2 +
      4/27*f^3*Real.sin (5*θ+α)*Real.sin (3*θ+α)^3 +
      2*h*f*g*Real.sin (2*θ)*Real.sin (5*θ+α)*Real.sin (2*θ+α+β) +
      h^2*f^2*(Real.sin (2*θ)^2-4/3*Real.sin (3*θ+α)^2) +
      4*h^3*g*Real.cos (5*θ+α)*Real.sin (2*θ+α+β) +
      4*h^4*f*Real.cos (2*θ) - 4*h^6
  let area (f g : ℝ) : ℝ≥0∞ :=
    ∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, if 0<T f g θ h then 1 else 0
  have transfer : area ‖A‖ ‖B‖ ≤ ENNReal.ofReal (limUnder atTop (fun R : ℝ => 2 * (5 : ℝ) * R - (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 5)) (R ^ 5)))).toReal)) :=
    h1 F hp hd hc
  have scale (f g s : ℝ) (hs : 0<s) :
      area (s^2*f) (s^3*g)=ENNReal.ofReal s*area f g := by
    dsimp only [area]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro θ
    let K := fun h : ℝ => if 0<T f g θ h then (1:ℝ≥0∞) else 0
    have hscale (t : ℝ) : T (s^2*f) (s^3*g) θ (s*t) = s^6*T f g θ t := by
      dsimp [T]
      ring
    calc
      _ = ∫⁻ h : ℝ, K (s⁻¹*h) := by
        apply lintegral_congr
        intro h
        have he := hscale (s⁻¹*h)
        rw [mul_inv_cancel_left₀ hs.ne'] at he
        simp only [K,he,mul_pos_iff_of_pos_left (pow_pos hs 6)]
      _ = _ := by
        simpa only [inv_inv] using positive_mul_integral K s⁻¹ (inv_pos.mpr hs)
  let f := ‖A‖
  let g := ‖B‖
  have hf : 0≤f := norm_nonneg _
  have hg : 0≤g := norm_nonneg _
  have hp' : 0<f+g := hpos
  let a := Real.sqrt f
  let b := g^(1/3:ℝ)
  have ha : 0≤a := Real.sqrt_nonneg _
  have ha2 : a^2=f := Real.sq_sqrt hf
  have hb : 0≤b := Real.rpow_nonneg hg _
  have hb3 : b^3=g := by
    dsimp [b]
    rw [←Real.rpow_natCast _ 3,←Real.rpow_mul hg]
    norm_num
  have bound : ENNReal.ofReal ((72/85)*max (7/4*a) (5/2*b)) < area f g := by
    by_cases h : 5/2*b ≤ 7/4*a
    · have ha' : 0<a := by
        by_contra! hz
        have az := le_antisymm hz ha
        have bz : b=0 := by linarith only [h,hb,az]
        rw [az] at ha2
        rw [bz] at hb3
        nlinarith only [ha2,hb3,hp']
      have he := scale 1 (g/a^3) a ha'
      rw [mul_one,ha2, show a^3*(g/a^3)=g by field_simp] at he
      rw [max_eq_left h, he]
      have hnorm : ENNReal.ofReal (17623/10000) < area 1 (g/a^3) :=
        h2 α β (g/a^3) (div_nonneg hg (pow_nonneg ha _))
      have hh : (72/85:ℝ)*(7/4*a) ≤ a*(17623/10000) := by linarith
      apply (ENNReal.ofReal_le_ofReal hh).trans_lt
      rw [ENNReal.ofReal_mul ha]
      exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr ha').ne' ENNReal.ofReal_ne_top hnorm
    · have hb' : 0<b := by linarith only [lt_of_not_ge h,ha]
      have hq : 0 ≤ f/b^2 := div_nonneg hf (sq_nonneg b)
      have he := scale (f/b^2) 1 b hb'
      rw [show b^2*(f/b^2)=f by field_simp,mul_one,hb3] at he
      rw [max_eq_right (le_of_not_ge h), he,show (72/85:ℝ)*(5/2*b)=b*(36/17) by ring,
        ENNReal.ofReal_mul hb]
      have hnorm : ENNReal.ofReal (36/17) < area (f/b^2) 1 := h3 α β (f/b^2) hq
      exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hb').ne' ENNReal.ofReal_ne_top hnorm
  have hh := bound.trans_le transfer
  by_contra! hn
  exact hh.not_ge (ENNReal.ofReal_le_ofReal hn)

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1
