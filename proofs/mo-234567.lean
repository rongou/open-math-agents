import OMAStatements.S_mo_234567

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_234567.main := by
  intro X _ k D hD _
  refine ⟨{ sieves := fun A => {S | OMA.S_mo_234567.Covers A S},
            top_mem' := ?_, pullback_stable' := ?_, transitive' := ?_ }, ?_⟩
  · intro A x hx
    exact ⟨A, 𝟙 A, rfl, hx, trivial⟩
  · intro A C S f hS x hx
    have hCA := leOfHom f
    obtain ⟨B, g, hBs, hxB, hg⟩ := hS x (hCA.2 hx)
    obtain ⟨OC, hOC, hC⟩ := C.relOpen
    obtain ⟨OB, hOB, hB⟩ := B.relOpen
    let B' : OMA.S_mo_234567.Patch D :=
      ⟨C.stage, C.carrier ∩ B.carrier, ⟨OC ∩ OB, hOC.inter hOB, by
        rw [hC, hB]
        have h1 : D C.stage ⊆ D B.stage := hD (hBs ▸ hCA.1)
        ext y
        simp only [Set.mem_inter_iff]
        constructor
        · rintro ⟨⟨a, b⟩, _, c⟩
          exact ⟨a, b, c⟩
        · rintro ⟨a, b, c⟩
          exact ⟨⟨a, b⟩, h1 a, c⟩⟩⟩
    have hB'C : B' ≤ C := ⟨le_rfl, Set.inter_subset_left⟩
    have hB'B : B' ≤ B := ⟨hBs ▸ hCA.1, Set.inter_subset_right⟩
    refine ⟨B', homOfLE hB'C, rfl, ⟨hx, hxB⟩, ?_⟩
    change S.arrows (homOfLE hB'C ≫ f)
    have : homOfLE hB'C ≫ f = homOfLE hB'B ≫ g := Subsingleton.elim _ _
    rw [this]
    exact S.downward_closed hg _
  · intro A S hS R hR x hx
    obtain ⟨B, f, hBs, hxB, hf⟩ := hS x hx
    obtain ⟨B', g, hB's, hxB', hg⟩ := hR hf x hxB
    exact ⟨B', g ≫ f, hB's.trans hBs, hxB', hg⟩
  · intro A S
    rfl
