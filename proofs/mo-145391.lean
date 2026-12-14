import OMAStatements.S_mo_145391

open OMA.S_mo_145391

theorem OMA.solution : type_of% @OMA.S_mo_145391.main := by
  intro V W X _ _ G H K f π choices hc hadj
  constructor
  · intro hall
    obtain ⟨g, hg, hgc⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hall
    refine ⟨⟨g, fun {u v} huv => hadj u v huv (g u) (hgc u) (g v) (hgc v)⟩, hg, hgc, ?_⟩
    intro v
    exact hc v (g v) (hgc v)
  · rintro ⟨g, hg, hgc, -⟩
    exact (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mpr ⟨g, hg, hgc⟩
