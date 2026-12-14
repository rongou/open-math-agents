import OMAStatements.S_mo_343318

-- Crux: For every universe u, every type Y : Type u, every topology on Y, and
-- every point y : Y, the degree-zero singular homology of Y with coefficients
-- AddCommGrpCat.of (ULift.{u} ℤ) is not a zero object of AddCommGrpCat.{u}.

open CategoryTheory CategoryTheory.Limits AlgebraicTopology OMA.S_mo_343318

universe u

private theorem singularHomology_zero_not_isZero
    (Y : Type u) [TopologicalSpace Y] (y : Y) :
    ¬ IsZero (((singularHomologyFunctor AddCommGrpCat.{u} 0).obj
      integerCoefficients).obj (TopCat.of Y)) := by
  intro hz
  let R : AddCommGrpCat.{u} := integerCoefficients
  let e := TopCat.singularHomology₀Iso (TopCat.of Y) R
  have hzero : IsZero (∐ fun _ : ZerothHomotopy Y ↦ R) := hz.of_iso e.symm
  have hι : Sigma.ι (fun _ : ZerothHomotopy Y ↦ R) (ZerothHomotopy.mk y) = 0 :=
    hzero.eq_of_tgt _ _
  have h : 𝟙 R = 0 := by
    simpa only [Sigma.ι_desc, zero_comp] using
      congrArg (fun f => f ≫ Sigma.desc (fun (_ : ZerothHomotopy Y) ↦ 𝟙 R)) hι
  have h1 : (1 : ℤ) = 0 :=
    congrArg (fun f : R ⟶ R => (f (ULift.up (1 : ℤ)) : ULift.{u} ℤ).down) h
  exact one_ne_zero h1

private theorem relativeHomology_univ_isZero (X : Type u) [TopologicalSpace X] (n : ℕ) :
    IsZero (relativeHomology X Set.univ n) := by
  let j : TopCat.of (Set.univ : Set X) ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let s : TopCat.of X ⟶ TopCat.of (Set.univ : Set X) :=
    TopCat.ofHom ⟨fun x => ⟨x, Set.mem_univ x⟩, continuous_id.subtype_mk _⟩
  have hs : s ≫ j = 𝟙 _ := by
    ext x
    rfl
  have hs' : integerChains.map s ≫ integerChains.map j = 𝟙 _ := by
    rw [← Functor.map_comp, hs]
    exact integerChains.map_id _
  haveI : Epi (integerChains.map j) := epi_of_epi_fac hs'
  exact Functor.map_isZero
    (HomologicalComplex.homologyFunctor AddCommGrpCat.{u} (ComplexShape.down ℕ) n)
    (isZero_cokernel_of_epi (integerChains.map j))

private def constFiberPoint {X : Type u} [TopologicalSpace X] (A : Set X) (x : A) :
    InclusionFiber A x := by
  let path : MoorePath X :=
    ⟨(ContinuousMap.const _ (x : X), ⟨1, Set.mem_Ioi.mpr zero_lt_one⟩), fun _ _ => rfl⟩
  exact ⟨(x, path), rfl, rfl⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343318.main) := by
  intro h
  obtain ⟨e⟩ := h PUnit Set.univ ⟨PUnit.unit, Set.mem_univ _⟩ 0
  exact singularHomology_zero_not_isZero _ (constFiberPoint Set.univ ⟨PUnit.unit, Set.mem_univ _⟩)
    ((relativeHomology_univ_isZero PUnit 1).of_iso e.symm)
