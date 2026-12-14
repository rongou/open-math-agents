import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
open Polynomial Metric Set Finset
def H1 : Prop :=
  ∀ t : ℂ, ‖t‖ ≤ 1 → ∃ (R : ℝ) (b a : ℂ), 0 < R ∧
      (∑ j ∈ Finset.range (6-1), ((j+1:ℕ):ℝ)*((fun k : ℕ => if k = 1 then (575/1000:ℝ) else if k = 2 then (786/1000:ℝ) else if k = 3 then (3/5:ℝ) else if k = 4 then (3/4:ℝ) else 0) (j+1))*‖1+b*(t^j-t^(6-1))‖*R^j) < 6*R^(6-1) ∧
      (∑ j ∈ Finset.range (6-1), ((fun k : ℕ => if k = 1 then (575/1000:ℝ) else if k = 2 then (786/1000:ℝ) else if k = 3 then (3/5:ℝ) else if k = 4 then (3/4:ℝ) else 0) (j+1))*‖(6:ℂ)*(1-t^(j+1))-(j+1:ℕ)*(1-t^6+a*(t^j-t^(6-1)))‖*R^(j+1)) ≤ 6*(1999/1000:ℝ)

def H2 : Prop :=
  (∀ t : ℂ, ‖t‖ ≤ 1 → ∃ (R : ℝ) (b a : ℂ), 0 < R ∧
      (∑ j ∈ Finset.range (6-1), ((j+1:ℕ):ℝ)*((fun k : ℕ => if k = 1 then (575/1000:ℝ) else if k = 2 then (786/1000:ℝ) else if k = 3 then (3/5:ℝ) else if k = 4 then (3/4:ℝ) else 0) (j+1))*‖1+b*(t^j-t^(6-1))‖*R^j) < 6*R^(6-1) ∧
      (∑ j ∈ Finset.range (6-1), ((fun k : ℕ => if k = 1 then (575/1000:ℝ) else if k = 2 then (786/1000:ℝ) else if k = 3 then (3/5:ℝ) else if k = 4 then (3/4:ℝ) else 0) (j+1))*‖(6:ℂ)*(1-t^(j+1))-(j+1:ℕ)*(1-t^6+a*(t^j-t^(6-1)))‖*R^(j+1)) ≤ 6*(1999/1000:ℝ)) → ∀ F : ℂ[X], F.Monic → F.natDegree = 6 → F.coeff 5 = 0 →
    Metric.diam (F.eval '' {z : ℂ | F.derivative.IsRoot z}) = 2 → ‖F.coeff 2‖ ≤ 786/1000 → ‖F.coeff 3‖ ≤ 3/5 → ‖F.coeff 4‖ ≤ 3/4 → 575/1000 < ‖F.coeff 1‖

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2
  exact h2 h1
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
