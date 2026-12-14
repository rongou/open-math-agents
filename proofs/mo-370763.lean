import OMAStatements.S_mo_370763

theorem OMA.solution : type_of% @OMA.S_mo_370763.main := by
  intro X _ _ x₀ e
  have hpc : PathConnectedSpace (Path x₀ x₀) := by
    obtain ⟨H⟩ := e.right_inv
    refine ⟨⟨Path.refl x₀⟩, fun p q => ?_⟩
    have h1 : Joined (e.toFun (e.invFun p)) p :=
      ⟨{ toFun := fun t => H (t, p)
         continuous_toFun := H.continuous.comp (Continuous.prodMk_left p)
         source' := H.map_zero_left p
         target' := H.map_one_left p }⟩
    have h2 : Joined (e.toFun (e.invFun p)) (e.toFun (e.invFun q)) :=
      (PathConnectedSpace.joined (e.invFun p) (e.invFun q)).map e.toFun.continuous
    have h3 : Joined (e.toFun (e.invFun q)) q :=
      ⟨{ toFun := fun t => H (t, q)
         continuous_toFun := H.continuous.comp (Continuous.prodMk_left q)
         source' := H.map_zero_left q
         target' := H.map_one_left q }⟩
    exact (h1.symm.trans h2).trans h3
  refine ⟨fun a b => ?_⟩
  refine Quotient.inductionOn₂ a b fun p q => Quotient.sound ?_
  obtain ⟨γ⟩ := hpc.joined p q
  have hcont : Continuous (fun (z : unitInterval × unitInterval) => (γ z.1) z.2) := by
    let f : C(unitInterval, C(unitInterval, X)) :=
      ⟨fun t => (γ t).toContinuousMap, continuous_induced_dom.comp γ.continuous⟩
    exact ContinuousMap.continuous_uncurry_of_continuous f
  exact ⟨{
    toFun := fun z => (γ z.1) z.2
    continuous_toFun := hcont
    map_zero_left := fun s => by simp [γ.source]
    map_one_left := fun s => by simp [γ.target]
    prop' := fun t s hs => by
      rcases hs with rfl | rfl
      · exact (γ t).source.trans p.source.symm
      · exact (γ t).target.trans p.target.symm }⟩
