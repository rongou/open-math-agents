import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section

def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 12 → ∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^n)) (R^n)))).toReal) ≤ (if n = 8 then (77/100:ℝ) else if n = 9 then 41/50 else if n = 10 then 841/1000 else if n = 11 then 431/500 else if n = 12 then 43/50 else if n = 13 then 827/1000 else if n = 14 then 33/40 else 2047/2500) →
    let caps : Array ℕ := if n = 10 then #[0, 0, 6680230191118, 1156762778291, 2713192484494, 12960320865872, 31703012051199, 43922815527112, 69268240213437, 0] else
    if n = 11 then #[0, 0, 7618793269533, 530598411303, 596264328976, 3676429279886, 12981553905718, 25687625515651, 45577181090977, 71097288527127, 0] else
    #[0, 0, 9318119478820, 243696076230, 150557233746, 751501221508, 4346101979232, 10886187405563, 23608461012048, 44565251946389, 69381081175770, 0]
    ∀ j, 2 ≤ j → j < n → ‖F.coeff j‖ ≤ (caps[j]?.getD 0 : ℝ) / 100000000000000

def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 12 → ∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
    Metric.diam (F.eval '' {z | F.derivative.IsRoot z}) = 2 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    F.eval '' {z | F.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
    ¬ (let caps : Array ℕ := if n = 10 then #[0, 0, 6680230191118, 1156762778291, 2713192484494, 12960320865872, 31703012051199, 43922815527112, 69268240213437, 0] else
    if n = 11 then #[0, 0, 7618793269533, 530598411303, 596264328976, 3676429279886, 12981553905718, 25687625515651, 45577181090977, 71097288527127, 0] else
    #[0, 0, 9318119478820, 243696076230, 150557233746, 751501221508, 4346101979232, 10886187405563, 23608461012048, 44565251946389, 69381081175770, 0]
    ∀ j, 2 ≤ j → j < n → ‖F.coeff j‖ ≤ (caps[j]?.getD 0 : ℝ) / 100000000000000)

def H3 : Prop :=
  ∀ n : ℕ, 13 ≤ n → n ≤ 15 → ∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^n)) (R^n)))).toReal) ≤ (if n = 8 then (77/100:ℝ) else if n = 9 then 41/50 else if n = 10 then 841/1000 else if n = 11 then 431/500 else if n = 12 then 43/50 else if n = 13 then 827/1000 else if n = 14 then 33/40 else 2047/2500) →
    let caps : Array ℕ := if n = 13 then #[0, 0, 32392270574278, 185815512256, 54071152247, 112956844583, 787932642959, 3793060671516, 10249370618748, 19679776582070, 43703082695132, 66689645636801, 0] else
    if n = 14 then #[0, 0, 14164401734420, 81462721271, 13203774697, 18725715498, 126509337010, 905823577779, 3776191057712, 9249937231766, 20094288590689, 38698087267287, 62332770521022, 0] else
    #[0, 0, 38676585113738, 28237134917, 3262280271, 4531098235, 19020140464, 163238947166, 1089655915372, 5657316904425, 18987660897182, 27260121133487, 36041658870649, 57724023697137, 0]
    ∀ j, 2 ≤ j → j < n → ‖F.coeff j‖ ≤ (caps[j]?.getD 0 : ℝ) / 100000000000000

def H4 : Prop :=
  ∀ n : ℕ, 13 ≤ n → n ≤ 15 → ∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
    Metric.diam (F.eval '' {z | F.derivative.IsRoot z}) = 2 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    F.eval '' {z | F.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
    ¬ (let caps : Array ℕ := if n = 13 then #[0, 0, 32392270574278, 185815512256, 54071152247, 112956844583, 787932642959, 3793060671516, 10249370618748, 19679776582070, 43703082695132, 66689645636801, 0] else
    if n = 14 then #[0, 0, 14164401734420, 81462721271, 13203774697, 18725715498, 126509337010, 905823577779, 3776191057712, 9249937231766, 20094288590689, 38698087267287, 62332770521022, 0] else
    #[0, 0, 38676585113738, 28237134917, 3262280271, 4531098235, 19020140464, 163238947166, 1089655915372, 5657316904425, 18987660897182, 27260121133487, 36041658870649, 57724023697137, 0]
    ∀ j, 2 ≤ j → j < n → ‖F.coeff j‖ ≤ (caps[j]?.getD 0 : ℝ) / 100000000000000)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro hd1 he1 hd2 he2 n hn hn15 F hF hd hc hD w u hu hcol
  by_contra! hsmall
  by_cases h : n ≤ 12
  · exact he1 n hn h F hF hd hc hD w u hu hcol (hd1 n hn h F hF hd hc w u hu hsmall)
  · exact he2 n (by omega) hn15 F hF hd hc hD w u hu hcol (hd2 n (by omega) hn15 F hF hd hc w u hu hsmall)
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
