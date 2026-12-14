import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1
import Mathlib

/-! Separate the large-quartic and large-cubic sextic strip estimates. -/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1
open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal

def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 6 → F.coeff 5 = 0 →
    3/4 ≤ ‖F.coeff 4‖ → ‖F.coeff 3‖ ≤ 1073/1000 → (73/100 : ℝ) < (limUnder atTop (fun R : ℝ => 2 * (6 : ℝ) * R -
    (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 6)) (R ^ 6)))).toReal))

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 6 → F.coeff 5 = 0 →
    ‖F.coeff 4‖ ≤ 3/4 → 3/5 ≤ ‖F.coeff 3‖ → (73/100 : ℝ) < (limUnder atTop (fun R : ℝ => 2 * (6 : ℝ) * R -
    (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 6)) (R ^ 6)))).toReal))

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1.H4 := by
  intro h1 h2
  exact ⟨h1,h2⟩

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1
