import OMAStatements.S_mo_71022
open OMA.S_mo_71022
theorem e (w : List ℕ) (h : ∀ k < w.length, 0 < k → ∃ a ∈ w.take k, a ∈ w.drop k) : Entangled w := by
  rintro u v hu hv rfl d
  have := List.length_pos_iff.2 hv
  obtain ⟨a, b, c⟩ := h u.length (by simp; omega) (List.length_pos_iff.2 hu)
  rw [List.take_left] at b
  rw [List.drop_left] at c
  exact d b c
theorem OMA.solution : type_of% @OMA.S_mo_71022.main :=
  ⟨⟨by unfold IsWord; decide, fun h => h [1, 2, 2, 1, 2] [3, 3, 3, 3] (by decide) (by decide) rfl fun _ a b => by simp at a b; omega⟩,
    ⟨by unfold IsWord; decide, fun h => h [1, 1] [2, 3, 2, 3, 3, 3, 2] (by decide) (by decide) rfl fun _ a b => by simp at a b; omega⟩,
    ⟨by unfold IsWord; decide, e _ (by decide)⟩, ⟨by unfold IsWord; decide, e _ (by decide)⟩⟩
