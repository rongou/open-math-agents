import OMAStatements.S_mo_481906

open OMA.S_mo_481906

theorem OMA.solution : type_of% @OMA.S_mo_481906.main := by
  intro K _ n m a r A
  have k (z : ℕ) (s : Finset (Fin n ⊕ Fin z)) :
      rowRank (pad A z) s = rowRank A s.toLeft := by
    unfold rowRank
    apply congrArg (fun P : Submodule K (Fin m → K) => Module.finrank K P)
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, h, rfl⟩
      cases i with
      | inl i => exact Submodule.subset_span ⟨i, Finset.mem_toLeft.mpr h, rfl⟩
      | inr i => exact Submodule.zero_mem _
    · apply Submodule.span_mono
      rintro _ ⟨i, h, rfl⟩
      exact ⟨Sum.inl i, Finset.mem_toLeft.mp h, rfl⟩
  have o (z t : ℕ) : attainable A a t ↔ attainable (pad A z) (a + z) t := by
    constructor
    · rintro ⟨s, j, w⟩
      refine ⟨s.disjSum Finset.univ, by simp [j], ?_⟩
      simpa [k] using w
    · rintro ⟨s, j, w⟩
      have d := Finset.card_toLeft_add_card_toRight (u := s)
      have e : s.toRight.card ≤ z := by simpa using s.toRight.card_le_univ
      obtain ⟨v, f, g⟩ := Finset.exists_subset_card_eq (s := s.toLeft) (n := a) (by omega)
      refine ⟨v, g, ?_⟩
      rw [k] at w
      exact le_trans (Submodule.finrank_mono (Submodule.span_mono (Set.image_mono f))) w
  refine ⟨fun z => o z r, ?_⟩
  intro l z b N
  have x : 4 ≤ b := by dsimp [b, z]; omega
  have y : N = 2 * b + 2 := by dsimp [N, b, z]; omega
  refine ⟨by nlinarith, by omega, ?_⟩
  by_cases c : a = 0
  · simp [c]
  · simpa only [attainable, Nat.lt_iff_le_pred (by omega : 0 < a)] using o z (a - 1)
