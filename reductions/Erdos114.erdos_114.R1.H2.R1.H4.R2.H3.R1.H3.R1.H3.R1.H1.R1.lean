import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H1_R1
open Polynomial MeasureTheory Filter Set Finset
open scoped ENNReal
def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 6 → F.coeff 5 = 0 →
    (limUnder atTop (fun R : ℝ => 2 * (6 : ℝ) * R - (μH[1] (F.eval ⁻¹' (Complex.ofReal '' Set.Icc (-(R ^ 6)) (R ^ 6)))).toReal)) ≤ 73/100 →
    ∀ k : ℕ, 2 ≤ k → k ≤ 2 →
    let sample : Array ℚ := #[0, 0, 1351/1000]
    let gain : Array ℚ := #[0, 0, 138832971/125000000]
    let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
    ∃ (ξ : Fin G.natDegree → ℂ), (List.ofFn ξ : Multiset ℂ) = G.roots ∧
    ∃ (i : Fin G.natDegree) (A : ℝ), 0 < A ∧ ‖ξ i‖ ≤ A ∧
      (∀ j, ‖ξ j‖ ≤ ‖ξ i‖) ∧
      (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
          ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) ≤ ENNReal.ofReal ((913/500:ℝ)*A) ∧
      (913/500:ℝ)*(gain[k]?.getD 0:ℚ)*A ≤ (73/100:ℝ)+(sample[k]?.getD 0:ℚ)*‖ξ i‖

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 6 → F.coeff 5 = 0 →
    
    ‖F.coeff 3‖ ≤ 3/5 →
    ‖F.coeff 4‖ ≤ 3/4 → (∀ k : ℕ, 2 ≤ k → k ≤ 2 →
    let sample : Array ℚ := #[0, 0, 1351/1000]
    let gain : Array ℚ := #[0, 0, 138832971/125000000]
    let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
    ∃ (ξ : Fin G.natDegree → ℂ), (List.ofFn ξ : Multiset ℂ) = G.roots ∧
    ∃ (i : Fin G.natDegree) (A : ℝ), 0 < A ∧ ‖ξ i‖ ≤ A ∧
      (∀ j, ‖ξ j‖ ≤ ‖ξ i‖) ∧
      (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
          ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) ≤ ENNReal.ofReal ((913/500:ℝ)*A) ∧
      (913/500:ℝ)*(gain[k]?.getD 0:ℚ)*A ≤ (73/100:ℝ)+(sample[k]?.getD 0:ℚ)*‖ξ i‖) → (‖F.coeff 4‖ ≤ 3/5 → ‖F.coeff 2‖ ≤ 709/1000) ∧ ‖F.coeff 2‖ ≤ 786/1000

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 F hF hd hc hs a0 a1
  exact h2 F hF hd hc a0 a1 (h1 F hF hd hc hs)
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H1_R1
