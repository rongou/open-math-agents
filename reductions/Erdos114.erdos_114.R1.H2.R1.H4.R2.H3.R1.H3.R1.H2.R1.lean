import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1
import Mathlib

/-! Separate radial descent for the quartic and cubic coefficients. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H2_R1
open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal

def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 6 → F.coeff 5 = 0 →
    (limUnder atTop (fun R : ℝ => 2 * (6 : ℝ) * R - (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 6)) (R ^ 6)))).toReal)) ≤ 73/100 →
    ‖F.coeff 4‖ ≤ 1219/1000

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 6 → F.coeff 5 = 0 →
    (limUnder atTop (fun R : ℝ => 2 * (6 : ℝ) * R - (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 6)) (R ^ 6)))).toReal)) ≤ 73/100 →
    ‖F.coeff 4‖ ≤ 1219/1000 →
    ‖F.coeff 3‖ ≤ 1073/1000

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1.H2 := by
  intro h1 h2 F hF hd hc hs
  exact h2 F hF hd hc hs (h1 F hF hd hc hs)

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H2_R1
