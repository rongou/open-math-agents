import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
open Polynomial Metric Set Finset
def H1 : Prop :=
  ∀ t : ℂ, ‖t‖ ≤ 1 → (-4096:ℝ) ≤ 4096*t.re → 4096*t.re ≤ 0 → (0:ℝ) ≤ 4096*t.im → 4096*t.im ≤ 2048 → ∃ (R : ℝ) (b a : ℂ), 0 < R ∧
      (∑ j ∈ Finset.range (7-1), ((j+1:ℕ):ℝ)*((fun k : ℕ => if k = 1 then (47/100:ℝ) else if k = 2 then (425/1000:ℝ) else if k = 3 then (271/1000:ℝ) else if k = 4 then (660/1000:ℝ) else if k = 5 then (755/1000:ℝ) else 0) (j+1))*‖1+b*(t^j-t^(7-1))‖*R^j) < 7*R^(7-1) ∧
      (∑ j ∈ Finset.range (7-1), ((fun k : ℕ => if k = 1 then (47/100:ℝ) else if k = 2 then (425/1000:ℝ) else if k = 3 then (271/1000:ℝ) else if k = 4 then (660/1000:ℝ) else if k = 5 then (755/1000:ℝ) else 0) (j+1))*‖(7:ℂ)*(1-t^(j+1))-(j+1:ℕ)*(1-t^7+a*(t^j-t^(7-1)))‖*R^(j+1)) ≤ 7*(1999/1000:ℝ)

def H2 : Prop :=
  ∀ t : ℂ, ‖t‖ ≤ 1 → (0:ℝ) ≤ 4096*t.re → 4096*t.re ≤ 4096 → (0:ℝ) ≤ 4096*t.im → 4096*t.im ≤ 2048 → ∃ (R : ℝ) (b a : ℂ), 0 < R ∧
      (∑ j ∈ Finset.range (7-1), ((j+1:ℕ):ℝ)*((fun k : ℕ => if k = 1 then (47/100:ℝ) else if k = 2 then (425/1000:ℝ) else if k = 3 then (271/1000:ℝ) else if k = 4 then (660/1000:ℝ) else if k = 5 then (755/1000:ℝ) else 0) (j+1))*‖1+b*(t^j-t^(7-1))‖*R^j) < 7*R^(7-1) ∧
      (∑ j ∈ Finset.range (7-1), ((fun k : ℕ => if k = 1 then (47/100:ℝ) else if k = 2 then (425/1000:ℝ) else if k = 3 then (271/1000:ℝ) else if k = 4 then (660/1000:ℝ) else if k = 5 then (755/1000:ℝ) else 0) (j+1))*‖(7:ℂ)*(1-t^(j+1))-(j+1:ℕ)*(1-t^7+a*(t^j-t^(7-1)))‖*R^(j+1)) ≤ 7*(1999/1000:ℝ)

def H3 : Prop :=
  ∀ t : ℂ, ‖t‖ ≤ 1 → (-4096:ℝ) ≤ 4096*t.re → 4096*t.re ≤ 0 → (2048:ℝ) ≤ 4096*t.im → 4096*t.im ≤ 4096 → ∃ (R : ℝ) (b a : ℂ), 0 < R ∧
      (∑ j ∈ Finset.range (7-1), ((j+1:ℕ):ℝ)*((fun k : ℕ => if k = 1 then (47/100:ℝ) else if k = 2 then (425/1000:ℝ) else if k = 3 then (271/1000:ℝ) else if k = 4 then (660/1000:ℝ) else if k = 5 then (755/1000:ℝ) else 0) (j+1))*‖1+b*(t^j-t^(7-1))‖*R^j) < 7*R^(7-1) ∧
      (∑ j ∈ Finset.range (7-1), ((fun k : ℕ => if k = 1 then (47/100:ℝ) else if k = 2 then (425/1000:ℝ) else if k = 3 then (271/1000:ℝ) else if k = 4 then (660/1000:ℝ) else if k = 5 then (755/1000:ℝ) else 0) (j+1))*‖(7:ℂ)*(1-t^(j+1))-(j+1:ℕ)*(1-t^7+a*(t^j-t^(7-1)))‖*R^(j+1)) ≤ 7*(1999/1000:ℝ)

def H4 : Prop :=
  ∀ t : ℂ, ‖t‖ ≤ 1 → (0:ℝ) ≤ 4096*t.re → 4096*t.re ≤ 4096 → (2048:ℝ) ≤ 4096*t.im → 4096*t.im ≤ 4096 → ∃ (R : ℝ) (b a : ℂ), 0 < R ∧
      (∑ j ∈ Finset.range (7-1), ((j+1:ℕ):ℝ)*((fun k : ℕ => if k = 1 then (47/100:ℝ) else if k = 2 then (425/1000:ℝ) else if k = 3 then (271/1000:ℝ) else if k = 4 then (660/1000:ℝ) else if k = 5 then (755/1000:ℝ) else 0) (j+1))*‖1+b*(t^j-t^(7-1))‖*R^j) < 7*R^(7-1) ∧
      (∑ j ∈ Finset.range (7-1), ((fun k : ℕ => if k = 1 then (47/100:ℝ) else if k = 2 then (425/1000:ℝ) else if k = 3 then (271/1000:ℝ) else if k = 4 then (660/1000:ℝ) else if k = 5 then (755/1000:ℝ) else 0) (j+1))*‖(7:ℂ)*(1-t^(j+1))-(j+1:ℕ)*(1-t^7+a*(t^j-t^(7-1)))‖*R^(j+1)) ≤ 7*(1999/1000:ℝ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 t ht
  have pos (s : ℂ) (hs : ‖s‖ ≤ 1) (hi : 0 ≤ s.im) : ∃ (R : ℝ) (b a : ℂ), 0 < R ∧
      (∑ j ∈ Finset.range (7-1), ((j+1:ℕ):ℝ)*((fun k : ℕ => if k = 1 then (47/100:ℝ) else if k = 2 then (425/1000:ℝ) else if k = 3 then (271/1000:ℝ) else if k = 4 then (660/1000:ℝ) else if k = 5 then (755/1000:ℝ) else 0) (j+1))*‖1+b*(s^j-s^(7-1))‖*R^j) < 7*R^(7-1) ∧
      (∑ j ∈ Finset.range (7-1), ((fun k : ℕ => if k = 1 then (47/100:ℝ) else if k = 2 then (425/1000:ℝ) else if k = 3 then (271/1000:ℝ) else if k = 4 then (660/1000:ℝ) else if k = 5 then (755/1000:ℝ) else 0) (j+1))*‖(7:ℂ)*(1-s^(j+1))-(j+1:ℕ)*(1-s^7+a*(s^j-s^(7-1)))‖*R^(j+1)) ≤ 7*(1999/1000:ℝ) := by
    have hre := abs_le.mp ((Complex.abs_re_le_norm s).trans hs)
    have him := (le_abs_self s.im).trans ((Complex.abs_im_le_norm s).trans hs)
    by_cases hr : s.re ≤ 0 <;> by_cases hu : 4096*s.im ≤ 2048
    · exact h1 s hs (by linarith) (by linarith) (by linarith) hu
    · exact h3 s hs (by linarith) (by linarith) (by linarith) (by linarith)
    · exact h2 s hs (by linarith) (by linarith) (by linarith) hu
    · exact h4 s hs (by linarith) (by linarith) (by linarith) (by linarith)
  by_cases hi : 0 ≤ t.im
  · exact pos t ht hi
  · have htc : ‖star t‖ ≤ 1 := by simpa only [norm_star] using ht
    obtain ⟨R,b,a,hR,hr,hv⟩ := pos (star t) htc (by simpa only [Complex.star_def,Complex.conj_im,neg_nonneg] using (le_of_not_ge hi))
    refine ⟨R,star b,star a,hR,?_,?_⟩
    · have e (j : ℕ) : 1+star b*(t^j-t^(7-1)) = star (1+b*((star t)^j-(star t)^(7-1))) := by simp
      simpa only [e,norm_star] using hr
    · have e (j : ℕ) : (7:ℂ)*(1-t^(j+1))-(j+1:ℕ)*(1-t^7+star a*(t^j-t^(7-1))) =
        star ((7:ℂ)*(1-(star t)^(j+1))-(j+1:ℕ)*(1-(star t)^7+a*((star t)^j-(star t)^(7-1)))) := by simp
      simpa only [e,norm_star] using hv

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1
