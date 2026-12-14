import OMAStatements.S_mo_464816

open OMA.S_mo_464816

-- term-mode proof: the power object is preimage under h-inverse action; every field closed by one simp or simpa.
theorem OMA.solution : type_of% @OMA.S_mo_464816.main := fun H _ X A =>
  ⟨⟨fun s h => {x | A.run x h⁻¹ ∈ s}, fun s => by simp [A.counit], fun s a b => by simp [A.comult]⟩,
   fun s x h => by simp [A.comult, A.counit],
   fun Z B R hR => ⟨fun z => {x | R z x}, ⟨fun z h => Set.ext fun x => ⟨fun hx => by simpa [B.comult, B.counit] using hR _ _ h⁻¹ hx, fun hx => by simpa [A.comult, A.counit] using hR _ _ h hx⟩, fun _ _ => Iff.rfl⟩, fun g hg => by ext; simp [hg.2]⟩,
   by rintro rfl; rfl⟩
