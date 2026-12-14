import OMAStatements.S_mo_132109

open CategoryTheory HomologicalComplex Opposite

lemma detect {A : Type} [Category.{0} A] [Abelian A] [EnoughProjectives A]
    {M N : A} (f : M ⟶ N)
    (h : ∀ P : A, Projective P → Function.Bijective (fun g : P ⟶ M => g ≫ f)) :
    IsIso f := by
  haveI : Mono f := ⟨fun {X} g₁ g₂ hg => by
    apply (cancel_epi (Projective.π X)).mp
    apply (h (Projective.over X) inferInstance).1
    simpa only [Category.assoc,hg]⟩
  obtain ⟨g,hg⟩ := (h (Projective.over N) inferInstance).2 (Projective.π N)
  haveI := epi_of_epi_fac hg
  exact isIso_of_mono_of_epi f

lemma exact_hom {A : Type} [Category.{0} A] [Abelian A] (P : A) (hp : Projective P) :
    (preadditiveCoyoneda.obj (op P)).PreservesHomology := by
  letI := (Projective.projective_iff_preservesEpimorphisms_preadditiveCoyoneda_obj P).mp hp
  apply Functor.preservesHomology_of_preservesEpis_and_kernels

theorem OMA.solution : type_of% @OMA.S_mo_132109.main := by
  intro A _ _ _ ι c X Y f
  constructor
  · intro h P hP
    letI := exact_hom P hP
    exact HomologicalComplex.quasiIso_map_of_preservesHomology f _
  · intro h
    constructor
    intro i
    apply (quasiIsoAt_iff f i).mpr
    let φ := (shortComplexFunctor A c i).map f
    let D : ShortComplex.LeftHomologyMapData φ
        ((shortComplexFunctor A c i).obj X).leftHomologyData
        ((shortComplexFunctor A c i).obj Y).leftHomologyData := default
    apply D.quasiIso_iff.mpr
    apply detect
    intro P hP
    let F := preadditiveCoyoneda.obj (op P)
    letI := exact_hom P hP
    have hq : ShortComplex.QuasiIso (F.mapShortComplex.map φ) :=
      (quasiIsoAt_iff _ i).mp ((h P hP).quasiIsoAt i)
    haveI := (D.quasiIso_map_iff F).mp hq
    exact ConcreteCategory.bijective_of_isIso (F.map D.φH)

