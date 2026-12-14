import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
open Polynomial MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section

def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 13 → F.coeff (13-1) = 0 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    limUnder atTop (fun R : ℝ => 2*(13:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^13)) (R^13)))).toReal) ≤ 827/1000 →
    let caps : Array ℕ := #[0, 0, 32392270574278, 185815512256, 54071152247, 112956844583, 787932642959, 3793060671516, 10249370618748, 19679776582070, 43703082695132, 66689645636801, 0]
    ∀ j, 2 ≤ j → j < 13 → ‖F.coeff j‖ ≤ (caps[j]?.getD 0 : ℝ) / 100000000000000

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 14 → F.coeff (14-1) = 0 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    limUnder atTop (fun R : ℝ => 2*(14:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^14)) (R^14)))).toReal) ≤ 33/40 →
    let caps : Array ℕ := #[0, 0, 14164401734420, 81462721271, 13203774697, 18725715498, 126509337010, 905823577779, 3776191057712, 9249937231766, 20094288590689, 38698087267287, 62332770521022, 0]
    ∀ j, 2 ≤ j → j < 14 → ‖F.coeff j‖ ≤ (caps[j]?.getD 0 : ℝ) / 100000000000000

def H3 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 15 → F.coeff (15-1) = 0 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    limUnder atTop (fun R : ℝ => 2*(15:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^15)) (R^15)))).toReal) ≤ 2047/2500 →
    let caps : Array ℕ := #[0, 0, 38676585113738, 28237134917, 3262280271, 4531098235, 19020140464, 163238947166, 1089655915372, 5657316904425, 18987660897182, 27260121133487, 36041658870649, 57724023697137, 0]
    ∀ j, 2 ≤ j → j < 15 → ‖F.coeff j‖ ≤ (caps[j]?.getD 0 : ℝ) / 100000000000000

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro h13 h14 h15 n hn hh F hF hd hc w u hu hl
  interval_cases n
  · exact h13 F hF hd hc w u hu (by simpa using hl)
  · exact h14 F hF hd hc w u hu (by simpa using hl)
  · exact h15 F hF hd hc w u hu (by simpa using hl)

end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1
