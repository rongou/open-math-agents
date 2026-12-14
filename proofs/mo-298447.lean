import OMAStatements.S_mo_298447
open OMA.S_mo_298447

-- Zero products and zero map close by simp; for the rational part ext reduces to d 1 = 0, from the Leibniz rule at 1 1.
theorem OMA.solution : type_of% @OMA.S_mo_298447.main := by
  refine ⟨fun _ => ⟨⟨0, 0, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, fun f => by ext; simp; simpa [rationalDi] using (f 1).2.1 1 1⟩ <;> simp [Preserves]
