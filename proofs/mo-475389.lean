import OMAStatements.S_mo_475389
import Mathlib
open OMA.S_mo_475389
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem tab : ∀ i j : Fin 8, i < j → rot i j ∈ generators ∨ scaleW (-1) (rot i j) ∈ generators := by decide
private theorem tab' : ∀ l ∈ generators, ∃ j : Fin 8, 0 < j ∧ (l = rot 0 j ∨ l = scaleW (-1) (rot 0 j)) := by
  intro l hl
  have h : generators.all (fun l => (List.finRange 8).any (fun j => decide (0 < j ∧ (l = rot 0 j ∨ l = scaleW (-1) (rot 0 j))))) = true := by decide
  obtain ⟨j, _, hj⟩ := List.any_eq_true.mp (List.all_eq_true.mp h l hl)
  exact ⟨j, of_decide_eq_true hj⟩
private theorem negA (l : Words) : arr (scaleW (-1) l) = -arr l := by
  funext m
  induction l with
  | nil => simp [arr, scaleW]
  | cons p l ih =>
    rcases p with ⟨a,b⟩
    simp [arr, scaleW] at ih ⊢
    split_ifs <;> simp_all <;> linarith
theorem OMA.solution : type_of% @OMA.S_mo_475389.main := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨i,j,h,rfl⟩
    rcases tab i j h with hg | hg
    · exact Submodule.subset_span ⟨_, hg, rfl⟩
    · have hm : arr (scaleW (-1) (rot i j)) ∈ Submodule.span ℝ (arr '' {l | l ∈ generators}) := Submodule.subset_span ⟨_, hg, rfl⟩
      rw [negA] at hm
      simpa using Submodule.neg_mem _ hm
  · apply Submodule.span_le.mpr
    rintro v ⟨l, hl, rfl⟩
    obtain ⟨j,hj,he⟩ := tab' l hl
    have hm : arr (rot 0 j) ∈ seven := Submodule.subset_span ⟨0,j,hj,rfl⟩
    rcases he with he|he
    · rw [he]; exact hm
    · rw [he, negA]; exact Submodule.neg_mem _ hm

