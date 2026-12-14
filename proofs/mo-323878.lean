import OMAStatements.S_mo_323878

-- Shorter proof of MathOverflow 323878.
-- Shorter proof contributor: @a847778751-sys

theorem OMA.solution : type_of% @OMA.S_mo_323878.main := by
  intro k V _ _ _ C _
  have key (L : Submodule k V) (h : Disjoint L C) :
      Module.finrank k (L.map C.mkQ) = Module.finrank k L ∧ Function.Injective (C.mkQ.domRestrict L) := by
    have hi : Function.Injective (C.mkQ.domRestrict L) := by simpa [Submodule.ker_mkQ] using h
    exact ⟨by rw [← LinearMap.range_domRestrict]; exact LinearMap.finrank_range_of_inj hi, hi⟩
  refine ⟨fun L hL h => ⟨(key L h).1.trans hL, (key L h).2⟩, ?_⟩
  intro A G hA hG h
  obtain ⟨L, hL⟩ := hG
  refine ⟨(key A ((h L hL).2.2.mono_left (h L hL).2.1)).1.trans hA, ?_, by simp only [Set.image_iUnion, Submodule.map_coe]⟩
  rintro M hM
  exact ⟨(key M (h M hM).2.2).1.trans (h M hM).1, Submodule.map_mono (h M hM).2.1⟩
