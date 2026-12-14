import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H2_R1_H2_R1
open Polynomial MeasureTheory Filter Set Finset
open scoped ENNReal
def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    (limUnder atTop (fun R : ℝ => 2 * (7 : ℝ) * R - (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 7)) (R ^ 7)))).toReal)) ≤ 367/500 →
    ∀ k : ℕ, 3 ≤ k → k ≤ 3 →
    let sample : Array ℚ := #[0, 0, 409/250, 29/50]
    let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000]
    let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
    ∃ (ξ : Fin G.natDegree → ℂ), (List.ofFn ξ : Multiset ℂ) = G.roots ∧
    ∃ (i : Fin G.natDegree) (A : ℝ), 0 < A ∧ ‖ξ i‖ ≤ A ∧
      (∀ j, ‖ξ j‖ ≤ ‖ξ i‖) ∧
      (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
          ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) ≤ ENNReal.ofReal ((913/500:ℝ)*A) ∧
      (913/500:ℝ)*(gain[k]?.getD 0:ℚ)*A ≤ (367/500:ℝ)+(sample[k]?.getD 0:ℚ)*‖ξ i‖

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    
    ‖F.coeff 5‖ ≤ (144189609120436/100000000000000) →
    ‖F.coeff 4‖ ≤ (139530422343849/100000000000000) → (∀ k : ℕ, 3 ≤ k → k ≤ 3 →
    let sample : Array ℚ := #[0, 0, 409/250, 29/50]
    let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000]
    let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
    ∃ (ξ : Fin G.natDegree → ℂ), (List.ofFn ξ : Multiset ℂ) = G.roots ∧
    ∃ (i : Fin G.natDegree) (A : ℝ), 0 < A ∧ ‖ξ i‖ ≤ A ∧
      (∀ j, ‖ξ j‖ ≤ ‖ξ i‖) ∧
      (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
          ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) ≤ ENNReal.ofReal ((913/500:ℝ)*A) ∧
      (913/500:ℝ)*(gain[k]?.getD 0:ℚ)*A ≤ (367/500:ℝ)+(sample[k]?.getD 0:ℚ)*‖ξ i‖) → ‖F.coeff 3‖ ≤ (27016430031140/100000000000000) ∧ ‖F.coeff 4‖ ≤ (65977762061405/100000000000000) ∧ ‖F.coeff 5‖ ≤ (85271513105918/100000000000000)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 F hF hd hc hs a0 a1
  exact h2 F hF hd hc a0 a1 (h1 F hF hd hc hs)
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H2_R1_H2_R1
