import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1
import Mathlib

/-! Use the degree-specific certified line constants in the chord-mean analytic mass theorem. -/
namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H1_R1
open Polynomial MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 9 → ∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
    Metric.diam (F.eval '' {z | F.derivative.IsRoot z}) = 2 →
    ∀ w u : ℂ, ‖u‖ = 1 →
      F.eval '' {z | F.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
      (if n = 8 then (77/100:ℝ) else 41/50) <
      limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
        (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^n)) (R^n)))).toReal)


/-- Chord-mean analytic mass estimate, with the affine collinear estimate as input. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ L : ℝ, 0 ≤ L →
    (∀ F : ℂ[X], F.Monic → F.natDegree = n → F.coeff (n-1) = 0 →
      Metric.diam (F.eval '' {z | F.derivative.IsRoot z}) = 2 →
      ∀ w u : ℂ, ‖u‖ = 1 →
      F.eval '' {z | F.derivative.IsRoot z} ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ)) →
      L < limUnder atTop (fun R : ℝ => 2*(n:ℝ)*R -
        (μH[1] (F.eval ⁻¹' ((fun t : ℝ => w+u*(t:ℂ)) '' Set.Icc (-(R^n)) (R^n)))).toReal)) →
    ∀ p : ℂ[X], p.Monic → p.natDegree = n →
    (∀ z : ℂ, p.derivative.IsRoot z → ‖p.eval z‖ = 1) →
    0 < Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2 →
    Erdos114.lemniscateLength p + ENNReal.ofReal
      (L * (Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2) ^ (n : ℝ)⁻¹ *
        (1 + ((n : ℝ)⁻¹) ^ 2 *
          (1 - (Metric.diam (p.eval '' {z | p.derivative.IsRoot z}) / 2) ^ 2))) ≤
      ENNReal.ofReal (2 * Real.pi - 2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
        Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2)


theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1.H1 := by
  intro hl hm n hn hn9 p hp hd hu hpos
  exact hm n (by omega) _ (by split_ifs <;> norm_num) (hl n hn hn9) p hp hd hu hpos

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H3_R1_H1_R1
