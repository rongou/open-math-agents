import OMAStatements.S_mo_210237
import Mathlib

open OMA.S_mo_210237

theorem OMA.solution : type_of% @OMA.S_mo_210237.main := by
  constructor
  · intro α z step
    have h1 : ∀ n : ℕ, ((stepPair step)^[n] (0, z)).1 = n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply']; simp [stepPair, ih]
    have h3 : ∀ n : ℕ, ((stepPair step)^[n + 1] (0, z)).2 =
        step n (((stepPair step)^[n] (0, z)).2) := by
      intro n
      rw [Function.iterate_succ_apply']; simp [stepPair, h1]
    refine ⟨rfl, h1, h3, ?_⟩
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [h3, ih]
  · intro α z step n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ← ih]
