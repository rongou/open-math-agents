import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1
import Mathlib

/-! Separate coefficient descent, critical-pair certificates and the two strip areas. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1
open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal

def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 6 → F.coeff 5 = 0 →
    (limUnder atTop (fun R : ℝ => 2 * (6 : ℝ) * R - (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 6)) (R ^ 6)))).toReal)) ≤ 73/100 →
    ‖F.coeff 3‖ ≤ 3/5 →
    ‖F.coeff 4‖ ≤ 3/4 →
    (‖F.coeff 4‖ ≤ 3/5 → ‖F.coeff 2‖ ≤ 709/1000) ∧ ‖F.coeff 2‖ ≤ 786/1000

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 6 → F.coeff 5 = 0 →
    Metric.diam (F.eval '' {z : ℂ | F.derivative.IsRoot z}) = 2 →
    ‖F.coeff 3‖ ≤ 3/5 →
    ‖F.coeff 4‖ ≤ 3/4 →
    (‖F.coeff 4‖ ≤ 3/5 → ‖F.coeff 2‖ ≤ 709/1000 → 670/1000 < ‖F.coeff 1‖) ∧ (‖F.coeff 2‖ ≤ 786/1000 → 575/1000 < ‖F.coeff 1‖)

def H3 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 6 → F.coeff 5 = 0 →
    ‖F.coeff 3‖ ≤ 3/5 →
    ‖F.coeff 4‖ ≤ 3/5 →
    ‖F.coeff 2‖ ≤ 709/1000 →
    670/1000 ≤ ‖F.coeff 1‖ →
    Real.pi/768*(91371/512) ≤ (limUnder atTop (fun R : ℝ => 2 * (6 : ℝ) * R - (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 6)) (R ^ 6)))).toReal))

def H4 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 6 → F.coeff 5 = 0 →
    ‖F.coeff 3‖ ≤ 3/5 →
    ‖F.coeff 4‖ ≤ 3/4 →
    3/5 ≤ ‖F.coeff 4‖ →
    ‖F.coeff 2‖ ≤ 786/1000 →
    575/1000 ≤ ‖F.coeff 1‖ →
    Real.pi/768*(182741/1024) ≤ (limUnder atTop (fun R : ℝ => 2 * (6 : ℝ) * R - (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 6)) (R ^ 6)))).toReal))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 F hF hd hc hdiam hfourth hthird
  by_contra! hs
  obtain ⟨qsmall,qmid⟩ := h1 F hF hd hc hs hthird hfourth
  obtain ⟨lsmall,lmid⟩ := h2 F hF hd hc hdiam hthird hfourth
  by_cases h : ‖F.coeff 4‖ ≤ 3/5
  · have bound := h3 F hF hd hc hthird h (qsmall h) (lsmall h (qsmall h)).le
    linarith only [bound,hs,Real.pi_gt_d6]
  · have bound := h4 F hF hd hc hthird hfourth (le_of_lt (lt_of_not_ge h)) qmid (lmid qmid).le
    linarith only [bound,hs,Real.pi_gt_d6]

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1
