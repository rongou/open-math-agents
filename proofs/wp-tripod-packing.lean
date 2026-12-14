import OMAStatements.S_wp_tripod_packing


open OMA.S_wp_tripod_packing in
theorem OMA.solution : type_of% @OMA.S_wp_tripod_packing.main :=
  ⟨fun n => sSup {s | IsPackingSize n s}, fun n _ =>
    have b : BddAbove {s | IsPackingSize n s} :=
      ⟨Fintype.card (Fin 3 → Fin n), fun _ ⟨a, h, _⟩ => h ▸ a.card_le_univ⟩
    ⟨Nat.sSup_mem ⟨0, ∅, rfl, by simp⟩ b, fun _ => le_csSup b⟩⟩
