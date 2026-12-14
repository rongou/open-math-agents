import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1
open Polynomial Metric Set Finset
def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 6 → F.coeff 5 = 0 →
    Metric.diam (F.eval '' {z : ℂ | F.derivative.IsRoot z}) = 2 → ‖F.coeff 2‖ ≤ 709/1000 → ‖F.coeff 3‖ ≤ 3/5 → ‖F.coeff 4‖ ≤ 3/5 → 670/1000 < ‖F.coeff 1‖

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 6 → F.coeff 5 = 0 →
    Metric.diam (F.eval '' {z : ℂ | F.derivative.IsRoot z}) = 2 → ‖F.coeff 2‖ ≤ 786/1000 → ‖F.coeff 3‖ ≤ 3/5 → ‖F.coeff 4‖ ≤ 3/4 → 575/1000 < ‖F.coeff 1‖

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 F hF hd hc diameter a3 a4
  exact ⟨fun b a2 => h1 F hF hd hc diameter a2 a3 b, fun a2 => h2 F hF hd hc diameter a2 a3 a4⟩
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1
