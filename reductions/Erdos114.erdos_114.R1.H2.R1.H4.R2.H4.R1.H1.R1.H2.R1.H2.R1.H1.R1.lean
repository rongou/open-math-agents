import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
noncomputable section

def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 9 → ∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
    Metric.diam (F.eval '' {z | F.derivative.IsRoot z}) = 2 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    F.eval '' {z | F.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
    (if n = 8 then (77/100:ℝ) else if n = 9 then 41/50 else if n = 10 then 841/1000 else if n = 11 then 431/500 else if n = 12 then 43/50 else if n = 13 then 827/1000 else if n = 14 then 33/40 else 2047/2500) < limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^n)) (R^n)))).toReal)

def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 15 → ∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
    Metric.diam (F.eval '' {z | F.derivative.IsRoot z}) = 2 →
    ∀ w u : ℂ, ‖u‖ = 1 →
    F.eval '' {z | F.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
    (if n = 8 then (77/100:ℝ) else if n = 9 then 41/50 else if n = 10 then 841/1000 else if n = 11 then 431/500 else if n = 12 then 43/50 else if n = 13 then 827/1000 else if n = 14 then 33/40 else 2047/2500) < limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R - (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^n)) (R^n)))).toReal)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro hs hl n hn hn15 F hF hd hc hD w u hu hcol
  by_cases h : n ≤ 9
  · exact hs n hn h F hF hd hc hD w u hu hcol
  · exact hl n (by omega) hn15 F hF hd hc hD w u hu hcol
end
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
