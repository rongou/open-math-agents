import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H1_R1
open Polynomial Metric Set Finset
def H1 : Prop :=
  ∀ t : ℂ, ‖t‖ ≤ 1 → ∃ (R : ℝ) (b a : ℂ), 0 < R ∧
      (∑ j ∈ Finset.range (7-1), ((j+1:ℕ):ℝ)*((fun k : ℕ => if k = 1 then (47/100:ℝ) else if k = 2 then (425/1000:ℝ) else if k = 3 then (271/1000:ℝ) else if k = 4 then (660/1000:ℝ) else if k = 5 then (755/1000:ℝ) else 0) (j+1))*‖1+b*(t^j-t^(7-1))‖*R^j) < 7*R^(7-1) ∧
      (∑ j ∈ Finset.range (7-1), ((fun k : ℕ => if k = 1 then (47/100:ℝ) else if k = 2 then (425/1000:ℝ) else if k = 3 then (271/1000:ℝ) else if k = 4 then (660/1000:ℝ) else if k = 5 then (755/1000:ℝ) else 0) (j+1))*‖(7:ℂ)*(1-t^(j+1))-(j+1:ℕ)*(1-t^7+a*(t^j-t^(7-1)))‖*R^(j+1)) ≤ 7*(1999/1000:ℝ)

def H2 : Prop :=
  (∀ t : ℂ, ‖t‖ ≤ 1 → ∃ (R : ℝ) (b a : ℂ), 0 < R ∧
      (∑ j ∈ Finset.range (7-1), ((j+1:ℕ):ℝ)*((fun k : ℕ => if k = 1 then (47/100:ℝ) else if k = 2 then (425/1000:ℝ) else if k = 3 then (271/1000:ℝ) else if k = 4 then (660/1000:ℝ) else if k = 5 then (755/1000:ℝ) else 0) (j+1))*‖1+b*(t^j-t^(7-1))‖*R^j) < 7*R^(7-1) ∧
      (∑ j ∈ Finset.range (7-1), ((fun k : ℕ => if k = 1 then (47/100:ℝ) else if k = 2 then (425/1000:ℝ) else if k = 3 then (271/1000:ℝ) else if k = 4 then (660/1000:ℝ) else if k = 5 then (755/1000:ℝ) else 0) (j+1))*‖(7:ℂ)*(1-t^(j+1))-(j+1:ℕ)*(1-t^7+a*(t^j-t^(7-1)))‖*R^(j+1)) ≤ 7*(1999/1000:ℝ)) → ∀ F : ℂ[X], F.Monic → F.natDegree = 7 → F.coeff 6 = 0 →
    Metric.diam (F.eval '' {z : ℂ | F.derivative.IsRoot z}) = 2 → ‖F.coeff 2‖ ≤ 425/1000 → ‖F.coeff 3‖ ≤ 271/1000 → ‖F.coeff 4‖ ≤ 660/1000 → ‖F.coeff 5‖ ≤ 755/1000 → 47/100 < ‖F.coeff 1‖

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2
  exact h2 h1
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H1_R1
