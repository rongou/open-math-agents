import OMAStatements.S_mo_452244

open OMA.S_mo_452244

theorem OMA.solution : type_of% @OMA.S_mo_452244.main := by
  intro G _ _ H V _ _ _ ρ r t
  refine ⟨⟨ρ.comp r, fun g => rfl, fun hr h => ?_⟩, ⟨Representation.tprod (ρ.comp r)
    (Representation.dual (ρ.comp t)), fun g => ?_⟩⟩
  · change ρ.character (r h) = ρ.character h
    rw [hr h]
  · rw [Representation.char_tensor, Pi.mul_apply, Representation.char_dual]
    change ρ.character (r g) * ρ.character (t g⁻¹) = _
    rw [map_inv]
