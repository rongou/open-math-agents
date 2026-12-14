import OMAStatements.S_mo_496319
import Mathlib
open OMA.S_mo_496319
theorem OMA.solution : type_of% @OMA.S_mo_496319.main := by
  intro I _ _ S hS x hx
  have hsum : ∑ i, (if i ∈ S then 1 / (S.card : ℝ) else 0) = 1 := by simp [Finset.sum_ite_mem, hS.ne_empty]
  refine ⟨fun i => if i ∈ S then 1 / (S.card : ℝ) else 0, fun i => by dsimp only; split_ifs <;> positivity, hsum, fun i hi => by simp [hi], fun i hi => by simp [hi], hsum.symm.le.trans (Finset.sum_le_sum fun i _ => ?_)⟩
  by_cases h : i ∈ S
  · simp only [score, h, if_true]
    exact le_mul_of_one_le_right (by positivity) (by simpa using Finset.prod_le_prod (s := S.erase i) (fun _ _ => zero_le_one) fun j _ => hx j)
  simp [h]
