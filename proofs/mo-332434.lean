import OMAStatements.S_mo_332434
import Mathlib.Tactic

open OMA.S_mo_332434

-- Moving coordinate j of block i changes the distance by delta (x i) j alone; these three deltas
-- determine a block (decide over the 16 blocks).
theorem OMA.solution : type_of% @OMA.S_mo_332434.main := fun m x y h => funext fun i => by
  have e (x : Word m) j : (distance x (landmark (some (i, j))) : ℤ) - distance x (landmark none) =
      (differences (x i) (mask j) : ℤ) - differences (x i) fun _ => false := by
    unfold distance
    push_cast
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i] <;> simp +contextual [landmark]
  refine (by decide : ∀ a b : Block, (∀ j, (differences a (mask j) : ℤ) - differences a (fun _ => false) =
    (differences b (mask j) : ℤ) - differences b fun _ => false) → a = b) _ _ fun j => ?_
  simp only [funext_iff] at h
  rw [← e, ← e, h, h]
