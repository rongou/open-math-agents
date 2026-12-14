import OMAStatements.S_mo_350503
open CategoryTheory

-- Same counterexample shape with Mathlib groupoids: E = X = SingleObj Unit (a point), B = Y = SingleObj ℤˣ.
-- Objects are Unit, so most fields hold by rfl; a point is not equivalent to SingleObj ℤˣ since 1 ≠ -1.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350503.main) := fun h =>
  let F := SingleObj.mapHom Unit ℤˣ 1
  let ⟨e, _⟩ := h _ _ _ _ (𝟭 _) F F (𝟭 _) ⟨Iso.refl _⟩ (fun _ _ _ _ _ => ⟨fun _ _ => Subtype.ext rfl⟩)
    (fun _ _ _ p _ => ⟨fun a b => Subtype.ext ((cancel_epi p).1 (a.2.trans b.2.symm))⟩)
    (fun _ => Function.bijective_id) fun _ => ⟨fun _ _ e => Subtype.ext (congrArg (·.1) e), fun g => ⟨⟨g.1, fun _ _ _ => rfl⟩, rfl⟩⟩
  units_ne_neg_self 1 (e.inverse.map_injective (X := ⟨⟩) (Y := ⟨⟩) rfl)
