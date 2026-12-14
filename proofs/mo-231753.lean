import OMAStatements.S_mo_231753
open OMA.S_mo_231753
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231753.main) := fun h => by
  obtain ⟨t, -, -, e⟩ := h 5 1 1 3 (by decide) (by decide) isCoprime_one_right isCoprime_one_right ⟨-1, 2, by decide⟩
    (.split _ _ _ (1, 1, 3) 5 1 1 3 (by decide) (by decide) (by decide) (by decide) rfl ⟨1, by decide⟩ rfl
      (.smooth _ _ _ (by decide)) (.smooth _ _ _ (by decide))
      (.split _ _ _ (2, 2, 1) 3 1 1 1 (by decide) (by decide) (by decide) (by decide) rfl ⟨2, by decide⟩ rfl
        (.smooth _ _ _ (by decide)) (.smooth _ _ _ (by decide)) (.smooth _ _ _ (by decide))))
  simp [ht] at e
  omega
