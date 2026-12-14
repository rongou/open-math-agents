import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
open Polynomial MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section

def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 14 → F.coeff (14-1) = 0 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    limUnder atTop (fun R : ℝ => 2*(14:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^14)) (R^14)))).toReal) ≤ 33/40 →
    ∀ k : ℕ, 2 ≤ k → k ≤ 9 →
      let sample : Array ℚ := #[0, 0, 280951195824479/50000000000000, 53877913640793/25000000000000, 53997235410193/50000000000000, 12326614138003/20000000000000, 757123554941/2000000000000, 12131744222157/50000000000000, 15892144209013/100000000000000, 10450124619293/100000000000000]
      let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000, 50832027/50000000, 505757547/500000000, 1008442061/1000000000, 1006454531/1000000000, 251273763/250000000]
      let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
      ∃ (ξ : Fin G.natDegree → ℂ), (List.ofFn ξ : Multiset ℂ) = G.roots ∧
      ∃ (i : Fin G.natDegree) (A : ℝ), 0 < A ∧ ‖ξ i‖ ≤ A ∧
        (∀ j, ‖ξ j‖ ≤ ‖ξ i‖) ∧
        (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
          ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) ≤
        ENNReal.ofReal ((913/500:ℝ)*A) ∧
        (913/500:ℝ)*(gain[k]?.getD 0:ℚ)*A ≤ (33/40:ℝ)+(sample[k]?.getD 0:ℚ)*‖ξ i‖

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 14 → F.coeff (14-1) = 0 →
    (∀ k : ℕ, 2 ≤ k → k ≤ 9 →
      let sample : Array ℚ := #[0, 0, 280951195824479/50000000000000, 53877913640793/25000000000000, 53997235410193/50000000000000, 12326614138003/20000000000000, 757123554941/2000000000000, 12131744222157/50000000000000, 15892144209013/100000000000000, 10450124619293/100000000000000]
      let gain : Array ℚ := #[0, 0, 138832971/125000000, 523596541/500000000, 1026171387/1000000000, 50832027/50000000, 505757547/500000000, 1008442061/1000000000, 1006454531/1000000000, 251273763/250000000]
      let G := C (F.natDegree.descFactorial k : ℂ)⁻¹ * derivative^[k] F
      ∃ (ξ : Fin G.natDegree → ℂ), (List.ofFn ξ : Multiset ℂ) = G.roots ∧
      ∃ (i : Fin G.natDegree) (A : ℝ), 0 < A ∧ ‖ξ i‖ ≤ A ∧
        (∀ j, ‖ξ j‖ ≤ ‖ξ i‖) ∧
        (ENNReal.ofReal Real.pi)⁻¹ * (∫⁻ z : ℂ, ENNReal.ofReal
          ((∑ j, ‖1/(z-ξ j)‖) - ‖∑ j, (1/(z-ξ j))‖)) ≤
        ENNReal.ofReal ((913/500:ℝ)*A) ∧
        (913/500:ℝ)*(gain[k]?.getD 0:ℚ)*A ≤ (33/40:ℝ)+(sample[k]?.getD 0:ℚ)*‖ξ i‖) →
    let caps : Array ℕ := #[0, 0, 14164401734420, 81462721271, 13203774697, 18725715498, 126509337010, 905823577779, 3776191057712, 9249937231766, 20094288590689, 38698087267287, 62332770521022, 0]
    ∀ j, 2 ≤ j → j < 14 → ‖F.coeff j‖ ≤ (caps[j]?.getD 0 : ℝ) / 100000000000000

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro hE hA F hF hd hc w u hu hl
  exact hA F hF hd hc (hE F hF hd hc w u hu hl)
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1
