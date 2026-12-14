import OMAStatements.S_mo_235588

/-!
# Pajor's lemma for finite set families

Credit: @Oceanswave

Every finite set family `F` on `Fin n` satisfies `F.card ≤ F.shatterer.card`
(`Finset.card_le_card_shatterer`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_235588.main :=
  fun _ F => F.card_le_card_shatterer
