import OMAStatements.S_mo_80383

-- Term proof: a prime strictly below c 0 would extend the chain via StrictMono.vecCons, contradicting hb.
theorem OMA.solution : type_of% @OMA.S_mo_80383.main := fun _ _ hb _ =>
  ⟨fun ⟨c,hc,hI⟩ => ⟨c 0, ⟨⟨⟩, fun _ _ hQ => of_not_not fun h => hb ⟨_, hc.vecCons (hQ.lt_of_not_ge h)⟩⟩, hI 0, c, hc, rfl⟩,
   fun ⟨_,_,hI,c,hc,h⟩ => ⟨c, hc, fun i => hI.trans (h ▸ hc.monotone i.zero_le)⟩⟩
