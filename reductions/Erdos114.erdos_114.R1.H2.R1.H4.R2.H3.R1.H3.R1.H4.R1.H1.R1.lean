import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1
import Mathlib

/-! Fix the selected coefficient magnitude by dilation, then apply the strip certificate. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1
open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal

def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 6 → F.coeff 5 = 0 →
    3/4 ≤ ‖F.coeff 4‖ →
    ∃ Q : ℂ[X], Q.Monic ∧ Q.natDegree = 6 ∧ Q.coeff 5 = 0 ∧ ‖Q.coeff 4‖ = 3/4 ∧ ‖Q.coeff 3‖ ≤ ‖F.coeff 3‖ ∧ (limUnder atTop (fun R : ℝ => 2 * (6 : ℝ) * R - (μH[1] (Q.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 6)) (R ^ 6)))).toReal)) ≤ (limUnder atTop (fun R : ℝ => 2 * (6 : ℝ) * R - (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 6)) (R ^ 6)))).toReal))

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 6 → F.coeff 5 = 0 →
    ‖F.coeff 4‖ = 3/4 →
    ‖F.coeff 3‖ ≤ 1073/1000 →
    Real.pi/512*(30457/256) ≤ (limUnder atTop (fun R : ℝ => 2 * (6 : ℝ) * R - (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 6)) (R ^ 6)))).toReal))

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1.H1 := by
  intro h1 h2 F hF hd hc hk hj
  obtain ⟨Q,hQ,hD,hC,hk',hj',hL⟩ := h1 F hF hd hc hk
  have bound := h2 Q hQ hD hC hk' (hj'.trans hj)
  have positive : (73/100:ℝ) < Real.pi/512*(30457/256) := by linarith only [Real.pi_gt_d6]
  exact (positive.trans_le bound).trans_le hL

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1
