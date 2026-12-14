import OMAStatements.S_mo_245405
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_245405.main := by
  refine ⟨?_, fun α β γ s a f g => ⟨Multiset.singleton_bind a f, by rw [Multiset.bind_singleton, Multiset.map_id'], Multiset.bind_assoc⟩⟩
  rintro ⟨join, h1, h2⟩
  have h := (h1 [true, false] [false, true]).2 (List.Perm.swap _ _ _)
  rw [h2] at h
  simp at h
