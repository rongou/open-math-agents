import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
open Polynomial Metric Set Finset
def H1 : Prop :=
  ∀ t : ℂ, ‖t‖ ≤ 1 → (-4096:ℝ) ≤ 4096*t.re → 4096*t.re ≤ -2048 → (2048:ℝ) ≤ 4096*t.im → 4096*t.im ≤ 3072 → ∃ (R : ℝ) (b a : ℂ), 0 < R ∧
      (∑ j ∈ Finset.range (7-1), ((j+1:ℕ):ℝ)*((fun k : ℕ => if k = 1 then (47/100:ℝ) else if k = 2 then (425/1000:ℝ) else if k = 3 then (271/1000:ℝ) else if k = 4 then (660/1000:ℝ) else if k = 5 then (755/1000:ℝ) else 0) (j+1))*‖1+b*(t^j-t^(7-1))‖*R^j) < 7*R^(7-1) ∧
      (∑ j ∈ Finset.range (7-1), ((fun k : ℕ => if k = 1 then (47/100:ℝ) else if k = 2 then (425/1000:ℝ) else if k = 3 then (271/1000:ℝ) else if k = 4 then (660/1000:ℝ) else if k = 5 then (755/1000:ℝ) else 0) (j+1))*‖(7:ℂ)*(1-t^(j+1))-(j+1:ℕ)*(1-t^7+a*(t^j-t^(7-1)))‖*R^(j+1)) ≤ 7*(1999/1000:ℝ)

def H2 : Prop :=
  ∀ t : ℂ, ‖t‖ ≤ 1 → (-2048:ℝ) ≤ 4096*t.re → 4096*t.re ≤ 0 → (2048:ℝ) ≤ 4096*t.im → 4096*t.im ≤ 3072 → ∃ (R : ℝ) (b a : ℂ), 0 < R ∧
      (∑ j ∈ Finset.range (7-1), ((j+1:ℕ):ℝ)*((fun k : ℕ => if k = 1 then (47/100:ℝ) else if k = 2 then (425/1000:ℝ) else if k = 3 then (271/1000:ℝ) else if k = 4 then (660/1000:ℝ) else if k = 5 then (755/1000:ℝ) else 0) (j+1))*‖1+b*(t^j-t^(7-1))‖*R^j) < 7*R^(7-1) ∧
      (∑ j ∈ Finset.range (7-1), ((fun k : ℕ => if k = 1 then (47/100:ℝ) else if k = 2 then (425/1000:ℝ) else if k = 3 then (271/1000:ℝ) else if k = 4 then (660/1000:ℝ) else if k = 5 then (755/1000:ℝ) else 0) (j+1))*‖(7:ℂ)*(1-t^(j+1))-(j+1:ℕ)*(1-t^7+a*(t^j-t^(7-1)))‖*R^(j+1)) ≤ 7*(1999/1000:ℝ)

def H3 : Prop :=
  ∀ t : ℂ, ‖t‖ ≤ 1 → (-4096:ℝ) ≤ 4096*t.re → 4096*t.re ≤ -2048 → (3072:ℝ) ≤ 4096*t.im → 4096*t.im ≤ 4096 → ∃ (R : ℝ) (b a : ℂ), 0 < R ∧
      (∑ j ∈ Finset.range (7-1), ((j+1:ℕ):ℝ)*((fun k : ℕ => if k = 1 then (47/100:ℝ) else if k = 2 then (425/1000:ℝ) else if k = 3 then (271/1000:ℝ) else if k = 4 then (660/1000:ℝ) else if k = 5 then (755/1000:ℝ) else 0) (j+1))*‖1+b*(t^j-t^(7-1))‖*R^j) < 7*R^(7-1) ∧
      (∑ j ∈ Finset.range (7-1), ((fun k : ℕ => if k = 1 then (47/100:ℝ) else if k = 2 then (425/1000:ℝ) else if k = 3 then (271/1000:ℝ) else if k = 4 then (660/1000:ℝ) else if k = 5 then (755/1000:ℝ) else 0) (j+1))*‖(7:ℂ)*(1-t^(j+1))-(j+1:ℕ)*(1-t^7+a*(t^j-t^(7-1)))‖*R^(j+1)) ≤ 7*(1999/1000:ℝ)

def H4 : Prop :=
  ∀ t : ℂ, ‖t‖ ≤ 1 → (-2048:ℝ) ≤ 4096*t.re → 4096*t.re ≤ 0 → (3072:ℝ) ≤ 4096*t.im → 4096*t.im ≤ 4096 → ∃ (R : ℝ) (b a : ℂ), 0 < R ∧
      (∑ j ∈ Finset.range (7-1), ((j+1:ℕ):ℝ)*((fun k : ℕ => if k = 1 then (47/100:ℝ) else if k = 2 then (425/1000:ℝ) else if k = 3 then (271/1000:ℝ) else if k = 4 then (660/1000:ℝ) else if k = 5 then (755/1000:ℝ) else 0) (j+1))*‖1+b*(t^j-t^(7-1))‖*R^j) < 7*R^(7-1) ∧
      (∑ j ∈ Finset.range (7-1), ((fun k : ℕ => if k = 1 then (47/100:ℝ) else if k = 2 then (425/1000:ℝ) else if k = 3 then (271/1000:ℝ) else if k = 4 then (660/1000:ℝ) else if k = 5 then (755/1000:ℝ) else 0) (j+1))*‖(7:ℂ)*(1-t^(j+1))-(j+1:ℕ)*(1-t^7+a*(t^j-t^(7-1)))‖*R^(j+1)) ≤ 7*(1999/1000:ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 t ht xl xh yl yh
  by_cases hx : 4096*t.re ≤ -2048 <;> by_cases hy : 4096*t.im ≤ 3072
  · exact h1 t ht xl hx yl hy
  · exact h3 t ht xl hx (by linarith) yh
  · exact h2 t ht (by linarith) xh yl hy
  · exact h4 t ht (by linarith) xh (by linarith) yh
end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1
