import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace EHP
theorem lintegral_comp_positive_mul (f : ℝ → ℝ≥0∞) (r : ℝ) (hr : 0 < r) :
    (∫⁻ x : ℝ, f (r * x)) = ENNReal.ofReal r⁻¹ * ∫⁻ x : ℝ, f x := by
  have H := (Homeomorph.mulLeft₀ r hr.ne').toMeasurableEquiv.measurableEmbedding.lintegral_map
    (μ := (volume : Measure ℝ)) f
  change (∫⁻ x, f x ∂Measure.map (fun x : ℝ => r * x) volume) =
    ∫⁻ x : ℝ, f (r * x) at H
  rw [Real.map_volume_mul_left hr.ne', lintegral_smul_measure,
    abs_of_pos (inv_pos.mpr hr)] at H
  exact H.symm

def cubicPhaseTest (n α β f g θ h : ℝ) : ℝ :=
  g ^ 2 * Real.sin (n * θ + α) ^ 2 * Real.sin ((n - 3) * θ + α + β) ^ 2 +
  4 / 27 * f ^ 3 * Real.sin (n * θ + α) * Real.sin ((n - 2) * θ + α) ^ 3 +
  2 * h * f * g * Real.sin (2 * θ) * Real.sin (n * θ + α) * Real.sin ((n - 3) * θ + α + β) +
  h ^ 2 * f ^ 2 * (Real.sin (2 * θ) ^ 2 - 4 / 3 * Real.sin ((n - 2) * θ + α) ^ 2) +
  4 * h ^ 3 * g * Real.cos (n * θ + α) * Real.sin ((n - 3) * θ + α + β) +
  4 * h ^ 4 * f * Real.cos (2 * θ) - 4 * h ^ 6

def quinticPhaseArea (α β f g : ℝ) : ℝ≥0∞ :=
  ∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, if 0<cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0

theorem quintic_phase_area_scale (α β f g s : ℝ) (hs : 0<s) :
    quinticPhaseArea α β (s^2*f) (s^3*g)=ENNReal.ofReal s*quinticPhaseArea α β f g := by
  unfold quinticPhaseArea
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro θ
  let F := fun h : ℝ => if 0<cubicPhaseTest 5 α β f g θ h then (1:ℝ≥0∞) else 0
  have hscale (t : ℝ) : cubicPhaseTest 5 α β (s^2*f) (s^3*g) θ (s*t) =
      s^6*cubicPhaseTest 5 α β f g θ t := by
    unfold cubicPhaseTest
    ring
  calc
    _ = ∫⁻ h : ℝ, F (s⁻¹*h) := by
      apply lintegral_congr
      intro h
      have he := hscale (s⁻¹*h)
      rw [mul_inv_cancel_left₀ hs.ne'] at he
      simp only [F,he,mul_pos_iff_of_pos_left (pow_pos hs 6)]
    _ = _ := by
      simpa only [inv_inv] using lintegral_comp_positive_mul F s⁻¹ (inv_pos.mpr hs)


end EHP

open EHP
open scoped ENNReal
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro h α ha β hb f hf
  have hp : 0 < f := by linarith
  let s := Real.sqrt f
  have hs : 0 < s := Real.sqrt_pos.mpr hp
  have hs₂ : s^2 = f := Real.sq_sqrt hp.le
  have he := quintic_phase_area_scale α β 1 (1/s^3) s hs
  have hg : s^3 * (1/s^3) = 1 := by field_simp
  rw [mul_one,hs₂,hg] at he
  have H : ENNReal.ofReal (17623/10000) < quinticPhaseArea α β 1 (1/s^3) := by
    have H' := h α β (1/s^3) (by positivity)
    norm_num [quinticPhaseArea,cubicPhaseTest] at H' ⊢
    exact H'
  have hbnd : (36/17:ℝ) ≤ s*(17623/10000) := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    rw [mul_pow,hs₂]
    linarith only [hf]
  have hh : ENNReal.ofReal (s*(17623/10000)) < quinticPhaseArea α β f 1 := by
    rw [he,ENNReal.ofReal_mul hs.le]
    exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top H
  have claim := (ENNReal.ofReal_le_ofReal hbnd).trans_lt hh
  norm_num [quinticPhaseArea,cubicPhaseTest] at claim ⊢
  exact claim
