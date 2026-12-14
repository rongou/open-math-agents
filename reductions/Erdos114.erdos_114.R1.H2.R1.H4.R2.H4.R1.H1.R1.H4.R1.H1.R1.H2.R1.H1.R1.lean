import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
open Polynomial MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section

def H1 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 10 → F.coeff (10-1) = 0 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    limUnder atTop (fun R : ℝ => 2*(10:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^10)) (R^10)))).toReal) ≤ 841/1000 →
    let caps : Array ℕ := #[0, 0, 6680230191118, 1156762778291, 2713192484494, 12960320865872, 31703012051199, 43922815527112, 69268240213437, 0]
    ∀ j, 2 ≤ j → j < 10 → ‖F.coeff j‖ ≤ (caps[j]?.getD 0 : ℝ) / 100000000000000

def H2 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 11 → F.coeff (11-1) = 0 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    limUnder atTop (fun R : ℝ => 2*(11:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^11)) (R^11)))).toReal) ≤ 431/500 →
    let caps : Array ℕ := #[0, 0, 7618793269533, 530598411303, 596264328976, 3676429279886, 12981553905718, 25687625515651, 45577181090977, 71097288527127, 0]
    ∀ j, 2 ≤ j → j < 11 → ‖F.coeff j‖ ≤ (caps[j]?.getD 0 : ℝ) / 100000000000000

def H3 : Prop :=
  ∀ F : ℂ[X], F.Monic → F.natDegree = 12 → F.coeff (12-1) = 0 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    limUnder atTop (fun R : ℝ => 2*(12:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^12)) (R^12)))).toReal) ≤ 43/50 →
    let caps : Array ℕ := #[0, 0, 9318119478820, 243696076230, 150557233746, 751501221508, 4346101979232, 10886187405563, 23608461012048, 44565251946389, 69381081175770, 0]
    ∀ j, 2 ≤ j → j < 12 → ‖F.coeff j‖ ≤ (caps[j]?.getD 0 : ℝ) / 100000000000000

theorem main : H1 → H2 → H3 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro h10 h11 h12 n hn hh F hF hd hc w u hu hl
  interval_cases n
  · exact h10 F hF hd hc w u hu (by simpa using hl)
  · exact h11 F hF hd hc w u hu (by simpa using hl)
  · exact h12 F hF hd hc w u hu (by simpa using hl)

end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
