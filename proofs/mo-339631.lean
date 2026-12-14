import OMAStatements.S_mo_339631

open OMA.S_mo_339631

namespace OMA.P_mo_339631

theorem refl_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) : IsSubdivision K K :=
  ⟨rfl, fun s hs => ⟨s, hs, le_refl _⟩⟩

end OMA.P_mo_339631

theorem OMA.solution : type_of% @OMA.S_mo_339631.main := by
  intro X Y _ _ _ _ hX _ e
  obtain ⟨⟨I, C⟩, ⟨f⟩⟩ := hX
  exact ⟨⟨I, C⟩, C, C, ⟨f⟩, ⟨f.trans e⟩,
    OMA.P_mo_339631.refl_sub C, OMA.P_mo_339631.refl_sub C⟩
