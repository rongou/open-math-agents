import OMAStatements.S_mo_244758

open Finset OMA.S_mo_244758
open scoped BigOperators

namespace HierarchicalIncrements

theorem child_sign (x : ℤ) (slot b c : Bool) :
    childPosition x slot b c ≠ 0 ∧
      decide (0 < childPosition x slot b c) = decide (0 < x) := by
  by_cases hs : 0 < x <;> cases slot <;> cases b <;> cases c <;>
    norm_num [childPosition, increment, sign, hs]

theorem descendant_sign (path : List (Bool × Bool × Bool)) (x : ℤ) (hx : x ≠ 0) :
    descendant x path ≠ 0 ∧
      decide (0 < descendant x path) = decide (0 < x) := by
  induction path generalizing x with
  | nil => exact ⟨hx, rfl⟩
  | cons step rest ih =>
      obtain ⟨slot, b, c⟩ := step
      obtain ⟨hy, hsign⟩ := child_sign x slot b c
      obtain ⟨hz, hrec⟩ := ih (childPosition x slot b c) hy
      exact ⟨hz, hrec.trans hsign⟩

theorem slot_count (depth : ℕ) : (slotPaths depth).length = 2 ^ depth := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      simp [slotPaths, ih, pow_succ, Nat.mul_two]

theorem moments :
    pairMean (fun s b _ => incr s b) = 0 ∧
    pairMean (fun s _ c => incr s c) = 0 ∧
    pairMean (fun s b _ => incr s b ^ 2) = 5 / 2 ∧
    pairMean (fun s _ c => incr s c ^ 2) = 5 / 2 ∧
    pairMean (fun s b c => incr s b * incr s c) = 9 / 4 := by
  norm_num [pairMean, incr, increment, sign, Fintype.sum_bool]

theorem covariance_paths (left right : List (Bool × Bool × Bool)) :
    pairMean (fun s b c =>
       incr (decide (0 < descendant (sign s) left)) b *
       incr (decide (0 < descendant (sign s) right)) c) = 9 / 4 := by
  have path_sign (s : Bool) (path : List (Bool × Bool × Bool)) :
      decide (0 < descendant (sign s) path) = s := by
    have hne : sign s ≠ 0 := by cases s <;> norm_num [sign]
    rw [(descendant_sign path (sign s) hne).2]
    cases s <;> norm_num [sign]
  simp_rw [path_sign]
  exact moments.2.2.2.2

theorem correlation :
    (pairMean (fun s b c => incr s b * incr s c) -
      pairMean (fun s b _ => incr s b) * pairMean (fun s _ c => incr s c)) /
    (pairMean (fun s b _ => incr s b ^ 2) -
      pairMean (fun s b _ => incr s b) ^ 2) = 9 / 10 := by
  obtain ⟨h1, h2, h3, _, h5⟩ := moments
  rw [h1, h2, h3, h5]
  norm_num

theorem independent_signs :
    pairMean (fun _ b _ => (sign b : ℚ)) = 0 ∧
    pairMean (fun _ _ c => (sign c : ℚ)) = 0 ∧
    pairMean (fun _ b c => (sign b : ℚ) * (sign c : ℚ)) = 0 := by
  norm_num [pairMean, sign, Fintype.sum_bool]


end HierarchicalIncrements

open HierarchicalIncrements

theorem OMA.solution : type_of% @OMA.S_mo_244758.main := by
  exact ⟨descendant_sign, slot_count, covariance_paths, correlation, independent_signs⟩
