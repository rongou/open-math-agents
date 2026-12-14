import OMAStatements.S_mo_232760
open OMA.S_mo_232760
theorem OMA.solution : type_of% @OMA.S_mo_232760.main := fun D hD {X Y} φ hφ => by
  obtain ⟨Z, f, hf, k⟩ := hD (fun a b => ∀ x : X, φ x a ↔ φ x b) ⟨fun _ _ => .rfl, fun h x => (h x).symm, fun h g x => (h x).trans (g x)⟩ (D.definable_kernel φ hφ)
  refine ⟨Z, _, _, D.definable_range f hf, D.definable_exists_preimage f φ hf hφ, fun y => ⟨f y, ⟨⟨y, rfl⟩, fun x => ⟨fun h => ⟨y, rfl, h⟩, fun ⟨w, e, h⟩ => ((k w y).2 e x).1 h⟩⟩, ?_⟩⟩
  rintro _ ⟨⟨w, rfl⟩, h⟩
  exact (k w y).1 fun x => ⟨fun p => (h x).2 ⟨w, rfl, p⟩, fun p => let ⟨u, e, q⟩ := (h x).1 p; ((k u w).2 e x).1 q⟩
