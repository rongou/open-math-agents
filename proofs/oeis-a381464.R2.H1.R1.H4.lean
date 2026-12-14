import OMAReductions.R_oeis_a381464_R2_H1_R1
import Mathlib

namespace A381464N9
open OMA.S_oeis_a381464

theorem fill_new (v : ℕ → ℕ) (k : ℕ) (h0 : v k = 0) (h1 : v (k + 1) = 0) :
    fill v k = Function.update v k (k + 1) := by
  have hs : sInf {t : ℕ | 1 ≤ t ∧ v (k + t) = 0} = 1 := by
    apply le_antisymm
    · exact Nat.sInf_le ⟨le_rfl, h1⟩
    · exact le_csInf ⟨1, le_rfl, h1⟩ (fun t ht => ht.1)
  unfold fill
  rw [if_pos h0, hs]

theorem fill_old (v : ℕ → ℕ) (k : ℕ) (h : v k ≠ 0) : fill v k = v := by
  unfold fill
  rw [if_neg h]

theorem step_new (v : ℕ → ℕ) (k : ℕ) (h0 : v k = 0) (h1 : v (k + 1) = 0) :
    step v k = Function.update (Function.update v k (k + 1)) (k + 1) (k * (k + 1)) := by
  unfold step
  rw [fill_new v k h0 h1, Function.update_self]

theorem step_old (v : ℕ → ℕ) (k : ℕ) (h : v k ≠ 0) :
    step v k = Function.update v (v k) (k * v k) := by
  unfold step
  rw [fill_old v k h]

theorem st1 : st 1 = Function.update (Function.update (st 0) 2 3) 3 6 := by
  show step (st 0) 2 = _
  have h0 : (st 0) 2 = 0 := by simp [Function.update_apply, st]
  have h1 : (st 0) (2 + 1) = 0 := by simp [Function.update_apply, st]
  rw [step_new _ _ h0 h1]
  all_goals first | rfl | norm_num

theorem st2 : st 2 = Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18 := by
  show step (st 1) 3 = _
  rw [st1]
  have hne : (Function.update (Function.update (st 0) 2 3) 3 6) 3 ≠ 0 := by simp [Function.update_apply, st]
  have hv : (Function.update (Function.update (st 0) 2 3) 3 6) 3 = 6 := by simp [Function.update_apply, st]
  rw [step_old _ _ hne, hv]
  all_goals first | rfl | norm_num

theorem st3 : st 3 = Function.update (Function.update (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 5) 5 20 := by
  show step (st 2) 4 = _
  rw [st2]
  have h0 : (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 = 0 := by simp [Function.update_apply, st]
  have h1 : (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) (4 + 1) = 0 := by simp [Function.update_apply, st]
  rw [step_new _ _ h0 h1]
  all_goals first | rfl | norm_num

theorem st4 : st 4 = Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 5) 5 20) 20 100 := by
  show step (st 3) 5 = _
  rw [st3]
  have hne : (Function.update (Function.update (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 5) 5 20) 5 ≠ 0 := by simp [Function.update_apply, st]
  have hv : (Function.update (Function.update (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 5) 5 20) 5 = 20 := by simp [Function.update_apply, st]
  rw [step_old _ _ hne, hv]
  all_goals first | rfl | norm_num

theorem st5 : st 5 = Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 5) 5 20) 20 100) 18 108 := by
  show step (st 4) 6 = _
  rw [st4]
  have hne : (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 5) 5 20) 20 100) 6 ≠ 0 := by simp [Function.update_apply, st]
  have hv : (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 5) 5 20) 20 100) 6 = 18 := by simp [Function.update_apply, st]
  rw [step_old _ _ hne, hv]
  all_goals first | rfl | norm_num

theorem st6 : st 6 = Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 5) 5 20) 20 100) 18 108) 7 8) 8 56 := by
  show step (st 5) 7 = _
  rw [st5]
  have h0 : (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 5) 5 20) 20 100) 18 108) 7 = 0 := by simp [Function.update_apply, st]
  have h1 : (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 5) 5 20) 20 100) 18 108) (7 + 1) = 0 := by simp [Function.update_apply, st]
  rw [step_new _ _ h0 h1]
  all_goals first | rfl | norm_num

theorem st7 : st 7 = Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 5) 5 20) 20 100) 18 108) 7 8) 8 56) 56 448 := by
  show step (st 6) 8 = _
  rw [st6]
  have hne : (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 5) 5 20) 20 100) 18 108) 7 8) 8 56) 8 ≠ 0 := by simp [Function.update_apply, st]
  have hv : (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 5) 5 20) 20 100) 18 108) 7 8) 8 56) 8 = 56 := by simp [Function.update_apply, st]
  rw [step_old _ _ hne, hv]
  all_goals first | rfl | norm_num

theorem st8 : st 8 = Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 5) 5 20) 20 100) 18 108) 7 8) 8 56) 56 448) 9 10) 10 90 := by
  show step (st 7) 9 = _
  rw [st7]
  have h0 : (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 5) 5 20) 20 100) 18 108) 7 8) 8 56) 56 448) 9 = 0 := by simp [Function.update_apply, st]
  have h1 : (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 5) 5 20) 20 100) 18 108) 7 8) 8 56) 56 448) (9 + 1) = 0 := by simp [Function.update_apply, st]
  rw [step_new _ _ h0 h1]
  all_goals first | rfl | norm_num

theorem st9 : st 9 = Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 5) 5 20) 20 100) 18 108) 7 8) 8 56) 56 448) 9 10) 10 90) 90 900 := by
  show step (st 8) 10 = _
  rw [st8]
  have hne : (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 5) 5 20) 20 100) 18 108) 7 8) 8 56) 56 448) 9 10) 10 90) 10 ≠ 0 := by simp [Function.update_apply, st]
  have hv : (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 5) 5 20) 20 100) 18 108) 7 8) 8 56) 56 448) 9 10) 10 90) 10 = 90 := by simp [Function.update_apply, st]
  rw [step_old _ _ hne, hv]
  all_goals first | rfl | norm_num

theorem st10 : st 10 = Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 5) 5 20) 20 100) 18 108) 7 8) 8 56) 56 448) 9 10) 10 90) 90 900) 11 12) 12 132 := by
  show step (st 9) 11 = _
  rw [st9]
  have h0 : (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 5) 5 20) 20 100) 18 108) 7 8) 8 56) 56 448) 9 10) 10 90) 90 900) 11 = 0 := by simp [Function.update_apply, st]
  have h1 : (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 5) 5 20) 20 100) 18 108) 7 8) 8 56) 56 448) 9 10) 10 90) 90 900) (11 + 1) = 0 := by simp [Function.update_apply, st]
  rw [step_new _ _ h0 h1]
  all_goals first | rfl | norm_num

theorem st11 : st 11 = Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 5) 5 20) 20 100) 18 108) 7 8) 8 56) 56 448) 9 10) 10 90) 90 900) 11 12) 12 132) 132 1584 := by
  show step (st 10) 12 = _
  rw [st10]
  have hne : (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 5) 5 20) 20 100) 18 108) 7 8) 8 56) 56 448) 9 10) 10 90) 90 900) 11 12) 12 132) 12 ≠ 0 := by simp [Function.update_apply, st]
  have hv : (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (st 0) 2 3) 3 6) 6 18) 4 5) 5 20) 20 100) 18 108) 7 8) 8 56) 56 448) 9 10) 10 90) 90 900) 11 12) 12 132) 12 = 132 := by simp [Function.update_apply, st]
  rw [step_old _ _ hne, hv]
  all_goals first | rfl | norm_num

end A381464N9

open OMA.S_oeis_a381464 in
theorem OMA.solution : OMA.R_oeis_a381464_R2_H1_R1.H4 := by
  refine ⟨?_, ?_⟩
  · show st (3 - 1) 3 ≠ 4
    rw [show (3 : ℕ) - 1 = 2 from rfl, A381464N9.st2]
    simp [Function.update_apply, st]
  · show st (12 - 1) 12 ≠ 14
    rw [show (12 : ℕ) - 1 = 11 from rfl, A381464N9.st11]
    simp [Function.update_apply, st]
