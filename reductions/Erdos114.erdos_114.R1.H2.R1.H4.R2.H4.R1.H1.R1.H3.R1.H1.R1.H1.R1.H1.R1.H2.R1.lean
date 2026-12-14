import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
open Polynomial MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section

def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 9 → F.coeff (9-1) = 0 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    limUnder atTop (fun R : ℝ => 2*(9:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^9)) (R^9)))).toReal) ≤ 41/50 →
    ∀ k : ℕ, 2 ≤ k → k ≤ 4 →
      let sample : Array ℚ := #[0, 0, 54813/25000, 82707/100000, 39313/100000]
      let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000]
      let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
      ∃ (ξ : Fin G.natDegree → ℂ), (List.ofFn ξ : Multiset ℂ) = G.roots ∧
      ∃ (i : Fin G.natDegree) (A : ℝ), 0 < A ∧ ‖ξ i‖ ≤ A ∧
        (∀ j, ‖ξ j‖ ≤ ‖ξ i‖) ∧
        (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
          ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) ≤
        ENNReal.ofReal ((913/500:ℝ)*A) ∧
        (913/500:ℝ)*(gain[k]?.getD 0:ℚ)*A ≤ (41/50:ℝ)+(sample[k]?.getD 0:ℚ)*‖ξ i‖

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 9 → F.coeff (9-1) = 0 →
    (∀ k : ℕ, 2 ≤ k → k ≤ 4 →
      let sample : Array ℚ := #[0, 0, 54813/25000, 82707/100000, 39313/100000]
      let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000]
      let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
      ∃ (ξ : Fin G.natDegree → ℂ), (List.ofFn ξ : Multiset ℂ) = G.roots ∧
      ∃ (i : Fin G.natDegree) (A : ℝ), 0 < A ∧ ‖ξ i‖ ≤ A ∧
        (∀ j, ‖ξ j‖ ≤ ‖ξ i‖) ∧
        (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
          ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) ≤
        ENNReal.ofReal ((913/500:ℝ)*A) ∧
        (913/500:ℝ)*(gain[k]?.getD 0:ℚ)*A ≤ (41/50:ℝ)+(sample[k]?.getD 0:ℚ)*‖ξ i‖) →
    let caps : Array ℕ := #[0,0,118500,19200,83400,325800,607000,819600,0,1000000]
    ∀ j, 2 ≤ j → j ≤ 9 → ‖F.coeff j‖ ≤ (caps[j]?.getD 0 : ℝ) / 1000000

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro hE hA F hF hd hc w u hu hl
  exact hA F hF hd hc (hE F hF hd hc w u hu hl)
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
