import OMAStatements.S_mo_85821

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open OMA.S_mo_85821

theorem OMA.solution : type_of% @OMA.S_mo_85821.main := by
  intro X S hS hgen hsum hlift
  obtain ⟨n, j, p, hjp⟩ := hsum
  obtain ⟨I, q, hq⟩ := hgen
  let L : (∐ fun _ : Fin n => structureModule X) ⟶ S.X₂ :=
    Sigma.desc (fun i => (hlift (Sigma.ι (fun _ : Fin n => structureModule X) i ≫ p)).choose)
  have hL : L ≫ S.g = p := by
    apply Sigma.hom_ext
    intro i
    simp only [L, Sigma.ι_desc_assoc]
    exact (hlift (Sigma.ι (fun _ : Fin n => structureModule X) i ≫ p)).choose_spec
  have hs : (j ≫ L) ≫ S.g = 𝟙 S.X₃ := by rw [Category.assoc, hL, hjp]
  haveI := hS.mono_f
  let sp := ShortComplex.Splitting.ofExactOfSection S hS.exact (j ≫ L) hs hS.mono_f
  haveI : IsSplitEpi sp.r := IsSplitEpi.mk' ⟨S.f, sp.f_r⟩
  exact ⟨I, q ≫ sp.r, epi_comp _ _⟩
