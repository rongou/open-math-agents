import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1
import Mathlib

/-! Separate the three certified radial descent stages. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H2_R1
open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal

def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    (limUnder atTop (fun R : ℝ => 2 * (7 : ℝ) * R - (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 7)) (R ^ 7)))).toReal)) ≤ 367/500 →
    ‖F.coeff 5‖ ≤ (144189609120436/100000000000000) ∧ ‖F.coeff 4‖ ≤ (139530422343849/100000000000000)

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    (limUnder atTop (fun R : ℝ => 2 * (7 : ℝ) * R - (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 7)) (R ^ 7)))).toReal)) ≤ 367/500 →
    ‖F.coeff 5‖ ≤ (144189609120436/100000000000000) →
    ‖F.coeff 4‖ ≤ (139530422343849/100000000000000) →
    ‖F.coeff 3‖ ≤ (27016430031140/100000000000000) ∧ ‖F.coeff 4‖ ≤ (65977762061405/100000000000000) ∧ ‖F.coeff 5‖ ≤ (85271513105918/100000000000000)

def H3 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    (limUnder atTop (fun R : ℝ => 2 * (7 : ℝ) * R - (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 7)) (R ^ 7)))).toReal)) ≤ 367/500 →
    ‖F.coeff 3‖ ≤ (27016430031140/100000000000000) →
    ‖F.coeff 4‖ ≤ (65977762061405/100000000000000) →
    ‖F.coeff 5‖ ≤ (85271513105918/100000000000000) →
    ‖F.coeff 2‖ ≤ 425/1000

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1.H2 := by
  intro h1 h2 h3 F hF hd hc hs
  obtain ⟨h5,h4⟩ := h1 F hF hd hc hs
  obtain ⟨h3',h4',h5'⟩ := h2 F hF hd hc hs h5 h4
  exact ⟨h3 F hF hd hc hs h3' h4' h5', by linarith, by linarith, by linarith⟩

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H2_R1
