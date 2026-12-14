import OMAStatements.S_mo_278914

open OMA.S_mo_278914

theorem OMA.solution : type_of% @OMA.S_mo_278914.main := by
  intro X _
  constructor
  · rintro ⟨⟨x₀, _⟩, hpre⟩
    refine ⟨⟨x₀⟩, ?_⟩
    intro g
    let f₁ : C(X, Prop) := ⟨fun x => (g x).1.1,
      continuous_fst.comp (continuous_subtype_val.comp g.continuous)⟩
    let f₂ : C(X, Prop) := ⟨fun x => (g x).1.2,
      continuous_snd.comp (continuous_subtype_val.comp g.continuous)⟩
    have hU : IsOpen {x : X | f₁ x} := continuous_Prop.mp f₁.continuous
    have hV : IsOpen {x : X | f₂ x} := continuous_Prop.mp f₂.continuous
    by_cases h1 : ∃ x : X, f₁ x
    · left
      refine ⟨f₁, ?_⟩
      ext x
      · rfl
      · refine ⟨False.elim, fun h2x => ?_⟩
        obtain ⟨x₁, hx₁⟩ := h1
        obtain ⟨z, -, hz1, hz2⟩ := hpre {x | f₁ x} {x | f₂ x} hU hV
          ⟨x₁, Set.mem_univ _, hx₁⟩ ⟨x, Set.mem_univ _, h2x⟩
        exact (g z).2 ⟨hz1, hz2⟩
    · right
      refine ⟨f₂, ?_⟩
      ext x
      · exact ⟨False.elim, fun h1x => h1 ⟨x, h1x⟩⟩
      · rfl
  · rintro ⟨⟨x₀⟩, hfork⟩
    refine ⟨⟨x₀, Set.mem_univ _⟩, ?_⟩
    intro U V hU hV ⟨x, _, hxU⟩ ⟨y, _, hyV⟩
    by_contra hdisj
    have hnot : ∀ z : X, ¬ (z ∈ U ∧ z ∈ V) := fun z ⟨hzU, hzV⟩ =>
      hdisj ⟨z, Set.mem_univ _, hzU, hzV⟩
    let g : C(X, Fork) :=
      ⟨fun z => ⟨(z ∈ U, z ∈ V), hnot z⟩,
        ((continuous_Prop.mpr hU).prodMk (continuous_Prop.mpr hV)).subtype_mk hnot⟩
    rcases hfork g with ⟨f, hf⟩ | ⟨f, hf⟩
    · have hy := congrArg (fun h : C(X, Fork) => (h y).1.2) hf
      change False = (y ∈ V) at hy
      exact hy.symm ▸ hyV
    · have hx := congrArg (fun h : C(X, Fork) => (h x).1.1) hf
      change False = (x ∈ U) at hx
      exact hx.symm ▸ hxU
