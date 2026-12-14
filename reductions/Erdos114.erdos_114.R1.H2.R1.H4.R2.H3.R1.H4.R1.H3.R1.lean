import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1
import Mathlib

/-! Separate the paired descent, signed variance lower bound, and paired strip area. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1
open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal

def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    (limUnder atTop (fun R : ℝ => 2 * (7 : ℝ) * R - (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 7)) (R ^ 7)))).toReal)) ≤ 367/500 →
    ‖F.coeff 5‖ ≤ 1/2 →
    ‖F.coeff 2‖ ≤ 159/500 ∧ ‖F.coeff 3‖ ≤ 27/100 ∧ ‖F.coeff 4‖ ≤ 33/50

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    Metric.diam (F.eval '' {z : ℂ | F.derivative.IsRoot z}) = 2 →
    F.eval '' {z : ℂ | F.derivative.IsRoot z} ⊆ Set.range Complex.ofReal →
    ‖F.coeff 2‖ ≤ 159/500 →
    ‖F.coeff 3‖ ≤ 27/100 →
    ‖F.coeff 4‖ ≤ 33/50 →
    ‖F.coeff 5‖ ≤ 1/2 →
    23/32 < ‖F.coeff 1‖

def H3 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    ‖F.coeff 2‖ ≤ 159/500 →
    ‖F.coeff 3‖ ≤ 27/100 →
    ‖F.coeff 4‖ ≤ 33/50 →
    ‖F.coeff 5‖ ≤ 1/2 →
    23/32 ≤ ‖F.coeff 1‖ →
    Real.pi/168*(10128/(256:ℝ)) ≤ (limUnder atTop (fun R : ℝ => 2 * (7 : ℝ) * R - (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 7)) (R ^ 7)))).toReal))

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1.H3 := by
  intro h1 h2 h3 F hF hd hc hdiam hcol ht
  by_contra! hs
  obtain ⟨a,b,c⟩ := h1 F hF hd hc hs ht
  have lin := h2 F hF hd hc hdiam hcol a b c ht
  have bound := h3 F hF hd hc a b c ht lin.le
  linarith only [bound,hs,Real.pi_gt_d2]

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1
