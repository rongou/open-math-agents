import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2
open Polynomial Set MeasureTheory Filter
open scoped ENNReal
def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 6 → F.coeff 5 = 0 →
    ‖F.coeff 4‖ = 3/4 →
    ‖F.coeff 3‖ ≤ 1073/1000 →
    ∃ Q : ℂ[X], Q.Monic ∧ Q.natDegree=6 ∧ Q.coeff 5=0 ∧ (limUnder atTop (fun R : ℝ => 2*(6:ℝ)*R-(μH[1] (Q.eval ⁻¹' (Complex.ofReal '' Icc (-(R^6)) (R^6)))).toReal)) ≤ (limUnder atTop (fun R : ℝ => 2*(6:ℝ)*R-(μH[1] (F.eval ⁻¹' (Complex.ofReal '' Icc (-(R^6)) (R^6)))).toReal)) ∧
      ENNReal.ofReal (Real.pi/512*(30457/256)) ≤ (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      if ({z : ℂ | (Q.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4
      then (1:ℝ≥0∞) else 0)

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree=6 → F.coeff 5=0 →
    ∀ a : ℝ, ENNReal.ofReal a ≤ (∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ,
      if ({z : ℂ | (F.eval z).im = 0 ∧ (Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard : ℝ≥0∞) ≤ 4
      then (1:ℝ≥0∞) else 0) → a ≤ (limUnder atTop (fun R : ℝ => 2*(6:ℝ)*R-(μH[1] (F.eval ⁻¹' (Complex.ofReal '' Icc (-(R^6)) (R^6)))).toReal))

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 F hF hd hc c1 c2
  obtain ⟨Q,hQ,hD,hC,hL,harea⟩ := h1 F hF hd hc c1 c2
  exact (h2 Q hQ hD hC _ harea).trans hL
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2
