import OMAReductions.R_Green72_green_72_variants_eventually_R1

open Green72

theorem OMA.solution : OMA.R_Green72_green_72_variants_eventually_R1.H2 := by
  intro N s hs hcard
  unfold NoKInLineFor
  refine le_antisymm allowedSetSize_le ?_
  have hb : BddAbove {r | ∃ t : Finset (ℕ × ℕ), r = t.card ∧ AllowedSet 3 N t} := by
    refine ⟨N * N, ?_⟩
    rintro r ⟨t, rfl, ht⟩
    calc t.card ≤ (Finset.range N ×ˢ Finset.range N).card :=
          Finset.card_le_card (fun i hi => Finset.mem_product.2
            ⟨Finset.mem_range.2 (ht.is_bounded i hi).1, Finset.mem_range.2 (ht.is_bounded i hi).2⟩)
      _ = N * N := by simp
  have h : s.card ≤ sSup {r | ∃ t : Finset (ℕ × ℕ), r = t.card ∧ AllowedSet 3 N t} :=
    le_csSup hb ⟨s, rfl, hs⟩
  unfold AllowedSetSize
  calc (3 - 1) * N = s.card := by omega
    _ ≤ _ := h
