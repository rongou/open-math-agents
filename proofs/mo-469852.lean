import OMAStatements.S_mo_469852

-- Term-mode proof: the weight part is one simpa; rho is the Lie hom built from (a • p).smulRight 1,
-- whose bracket condition is closed by ext, simp and ring.
theorem OMA.solution : type_of% @OMA.S_mo_469852.main :=
  letI : LieRing (Module.End ℂ ℂ) := .ofAssociativeRing
  fun L _ _ H c hc p hp hn => ⟨fun α ⟨v,hv,he⟩ => by simpa [hc, hv] using (he c).symm, fun a => ⟨⟨(a • p).smulRight 1, by intros; ext; simp [hp, Ring.lie_def]; ring⟩, (a • p).comp H.incl.1, by simp [hn], fun h ⟨x,y,e⟩ => by simp [e, hp], fun _ _ => rfl, fun W _ => eq_bot_or_eq_top W⟩⟩
