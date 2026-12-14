import OMAStatements.S_mo_495841
import Mathlib
open Finset
theorem OMA.solution : type_of% @OMA.S_mo_495841.main := by
  intro A B P _ _ _ c₁ L f q k r c a g
  have h : a = (-1 : B) ^ r * g := by
    simp only [a, g, map_neg, mul_sum]
    refine sum_congr rfl fun i d => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (mem_range.1 d))
    rw [Nat.add_sub_cancel_left, neg_pow, pow_add]
    ring
  refine ⟨map_neg _ _, h, by rw [h]; exact (isUnit_neg_one.pow r).mul_right_eq_zero, ?_⟩
  rw [h, ← show f ((-1 : A) ^ r) = (-1 : B) ^ r by simp, k]
  simp only [g, map_sum, k]
