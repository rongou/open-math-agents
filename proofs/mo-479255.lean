import OMAStatements.S_mo_479255
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_479255.main := by
  refine ⟨1, fun _ => 1, ∅, one_pos, fun _ => one_pos, ⟨⟨0, 0⟩, by simp⟩, ?_⟩
  rintro ⟨E, a, -, -, -, b⟩
  rw [Finset.eq_empty_of_forall_notMem fun e he => (a e he).ne (Subsingleton.elim _ _)] at b
  simpa using congrArg (⟨0, 0⟩ ∈ ·) b

