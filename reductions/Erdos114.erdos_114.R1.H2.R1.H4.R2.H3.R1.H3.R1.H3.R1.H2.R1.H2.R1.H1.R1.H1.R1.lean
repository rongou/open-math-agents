import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Polynomial Metric Set Finset
def H1 : Prop :=
  ∀ t : ℂ, ‖t‖ ≤ 1 → (-4096:ℝ) ≤ 4096*t.re → 4096*t.re ≤ -2048 → (0:ℝ) ≤ 4096*t.im → 4096*t.im ≤ 1024 → ∃ (R : ℝ) (b a : ℂ), 0 < R ∧
      (∑ j ∈ Finset.range (6-1), ((j+1:ℕ):ℝ)*((fun k : ℕ => if k = 1 then (575/1000:ℝ) else if k = 2 then (786/1000:ℝ) else if k = 3 then (3/5:ℝ) else if k = 4 then (3/4:ℝ) else 0) (j+1))*‖1+b*(t^j-t^(6-1))‖*R^j) < 6*R^(6-1) ∧
      (∑ j ∈ Finset.range (6-1), ((fun k : ℕ => if k = 1 then (575/1000:ℝ) else if k = 2 then (786/1000:ℝ) else if k = 3 then (3/5:ℝ) else if k = 4 then (3/4:ℝ) else 0) (j+1))*‖(6:ℂ)*(1-t^(j+1))-(j+1:ℕ)*(1-t^6+a*(t^j-t^(6-1)))‖*R^(j+1)) ≤ 6*(1999/1000:ℝ)

def H2 : Prop :=
  ∀ t : ℂ, ‖t‖ ≤ 1 → (-2048:ℝ) ≤ 4096*t.re → 4096*t.re ≤ 0 → (0:ℝ) ≤ 4096*t.im → 4096*t.im ≤ 1024 → ∃ (R : ℝ) (b a : ℂ), 0 < R ∧
      (∑ j ∈ Finset.range (6-1), ((j+1:ℕ):ℝ)*((fun k : ℕ => if k = 1 then (575/1000:ℝ) else if k = 2 then (786/1000:ℝ) else if k = 3 then (3/5:ℝ) else if k = 4 then (3/4:ℝ) else 0) (j+1))*‖1+b*(t^j-t^(6-1))‖*R^j) < 6*R^(6-1) ∧
      (∑ j ∈ Finset.range (6-1), ((fun k : ℕ => if k = 1 then (575/1000:ℝ) else if k = 2 then (786/1000:ℝ) else if k = 3 then (3/5:ℝ) else if k = 4 then (3/4:ℝ) else 0) (j+1))*‖(6:ℂ)*(1-t^(j+1))-(j+1:ℕ)*(1-t^6+a*(t^j-t^(6-1)))‖*R^(j+1)) ≤ 6*(1999/1000:ℝ)

def H3 : Prop :=
  ∀ t : ℂ, ‖t‖ ≤ 1 → (-4096:ℝ) ≤ 4096*t.re → 4096*t.re ≤ -2048 → (1024:ℝ) ≤ 4096*t.im → 4096*t.im ≤ 2048 → ∃ (R : ℝ) (b a : ℂ), 0 < R ∧
      (∑ j ∈ Finset.range (6-1), ((j+1:ℕ):ℝ)*((fun k : ℕ => if k = 1 then (575/1000:ℝ) else if k = 2 then (786/1000:ℝ) else if k = 3 then (3/5:ℝ) else if k = 4 then (3/4:ℝ) else 0) (j+1))*‖1+b*(t^j-t^(6-1))‖*R^j) < 6*R^(6-1) ∧
      (∑ j ∈ Finset.range (6-1), ((fun k : ℕ => if k = 1 then (575/1000:ℝ) else if k = 2 then (786/1000:ℝ) else if k = 3 then (3/5:ℝ) else if k = 4 then (3/4:ℝ) else 0) (j+1))*‖(6:ℂ)*(1-t^(j+1))-(j+1:ℕ)*(1-t^6+a*(t^j-t^(6-1)))‖*R^(j+1)) ≤ 6*(1999/1000:ℝ)

def H4 : Prop :=
  ∀ t : ℂ, ‖t‖ ≤ 1 → (-2048:ℝ) ≤ 4096*t.re → 4096*t.re ≤ 0 → (1024:ℝ) ≤ 4096*t.im → 4096*t.im ≤ 2048 → ∃ (R : ℝ) (b a : ℂ), 0 < R ∧
      (∑ j ∈ Finset.range (6-1), ((j+1:ℕ):ℝ)*((fun k : ℕ => if k = 1 then (575/1000:ℝ) else if k = 2 then (786/1000:ℝ) else if k = 3 then (3/5:ℝ) else if k = 4 then (3/4:ℝ) else 0) (j+1))*‖1+b*(t^j-t^(6-1))‖*R^j) < 6*R^(6-1) ∧
      (∑ j ∈ Finset.range (6-1), ((fun k : ℕ => if k = 1 then (575/1000:ℝ) else if k = 2 then (786/1000:ℝ) else if k = 3 then (3/5:ℝ) else if k = 4 then (3/4:ℝ) else 0) (j+1))*‖(6:ℂ)*(1-t^(j+1))-(j+1:ℕ)*(1-t^6+a*(t^j-t^(6-1)))‖*R^(j+1)) ≤ 6*(1999/1000:ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 t ht xl xh yl yh
  by_cases hx : 4096*t.re ≤ -2048 <;> by_cases hy : 4096*t.im ≤ 1024
  · exact h1 t ht xl hx yl hy
  · exact h3 t ht xl hx (by linarith) yh
  · exact h2 t ht (by linarith) xh yl hy
  · exact h4 t ht (by linarith) xh (by linarith) yh
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
