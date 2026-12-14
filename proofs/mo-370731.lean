import OMAStatements.S_mo_370731

/- Crux: For every compact topological space X, every small filtered category J,
every functor F from J to types, and every colimit cocone c of F, the cocone
obtained by applying the functor of locally constant maps from X to c is a
colimit cocone of the resulting diagram of types. -/

open CategoryTheory CategoryTheory.Limits OMA.S_mo_370731

universe u v w

private def q0 (X : Type) [TopologicalSpace X] :
    Type w ⥤ Type w where
  obj Y := LocallyConstant X Y
  map f := ↾(LocallyConstant.map f)
  map_id _ := by
    ext f x
    rfl
  map_comp _ _ := by
    ext f x
    rfl

private lemma q1 {J : Type u} [Category.{v} J] [IsFiltered J]
    {i : J} {A : Type w} {s : Finset A}
    {p : ∀ {j : J}, (i ⟶ j) → A → Prop}
    (stable : ∀ {j k : J} (f : i ⟶ j) (g : j ⟶ k) (a : A), p f a → p (f ≫ g) a)
    (each : ∀ a ∈ s, ∃ (j : J) (f : i ⟶ j), p f a) :
    ∃ (j : J) (f : i ⟶ j), ∀ a ∈ s, p f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨i, 𝟙 i, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨j, f, hf⟩ := ih fun b hb => each b (Finset.mem_insert_of_mem hb)
    obtain ⟨k, g, hg⟩ := each a (Finset.mem_insert_self a s)
    obtain ⟨l, fj, gk, _⟩ := IsFilteredOrEmpty.cocone_objs j k
    let e := IsFiltered.coeqHom (f ≫ fj) (g ≫ gk)
    have he : (f ≫ fj) ≫ e = (g ≫ gk) ≫ e := IsFiltered.coeq_condition _ _
    refine ⟨_, (f ≫ fj) ≫ e, ?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rw [he]
      exact stable _ e _ (stable g gk _ hg)
    · exact stable _ e _ (stable f fj _ (hf b hb))

private noncomputable def q2 (X : Type) [TopologicalSpace X]
    [CompactSpace X] {J : Type u} [Category.{v} J] [IsFiltered J]
    {F : J ⥤ Type w} {c : Cocone F} (hc : IsColimit c) :
    IsColimit ((q0 X).mapCocone c) := by
  classical
  apply Types.FilteredColimit.isColimitOf'
  · intro f
    change LocallyConstant X c.pt at f
    letI := f.range_finite.fintype
    choose i y hy using fun a : Set.range f => Types.jointly_surjective_of_isColimit hc a.val
    let stages : Finset J := Finset.univ.image i
    let j := IsFiltered.sup stages ∅
    let toStage (a : Set.range f) : i a ⟶ j :=
      IsFiltered.toSup stages ∅ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
    let lift (a : Set.range f) : F.obj j := F.map (toStage a) (y a)
    let g : LocallyConstant X (F.obj j) :=
      ⟨fun x => lift ⟨f x, Set.mem_range_self x⟩, by
        rw [IsLocallyConstant.iff_eventually_eq]
        intro x
        filter_upwards [f.isLocallyConstant.eventually_eq x] with z hz
        exact congrArg lift (Subtype.ext hz)⟩
    refine ⟨j, g, LocallyConstant.ext fun x => ?_⟩
    let a : Set.range f := ⟨f x, Set.mem_range_self x⟩
    change a.val = c.ι.app j (F.map (toStage a) (y a))
    exact (hy a).symm.trans (CategoryTheory.congr_fun (c.w (toStage a)) (y a)).symm
  · intro i f g h
    change LocallyConstant X (F.obj i) at f g
    let pair : LocallyConstant X (F.obj i × F.obj i) :=
      ⟨fun x => (f x, g x), f.isLocallyConstant.prodMk g.isLocallyConstant⟩
    let s := pair.range_finite.toFinset
    have hs : ∀ a ∈ s, ∃ (j : J) (k : i ⟶ j), F.map k a.1 = F.map k a.2 := by
      intro a ha
      have hmem : a ∈ Set.range pair := (Set.Finite.mem_toFinset _).mp ha
      obtain ⟨x, rfl⟩ := hmem
      apply (Types.FilteredColimit.isColimit_eq_iff' hc (f x) (g x)).mp
      exact congrArg (fun z : LocallyConstant X c.pt => z x) h
    obtain ⟨j, k, hk⟩ := q1 (s := s)
      (p := fun {_} k a => F.map k a.1 = F.map k a.2)
      (fun f g a h => by
        rw [F.map_comp]
        exact congrArg (F.map g) h) hs
    exact ⟨j, k, LocallyConstant.ext fun x =>
      hk (pair x) ((Set.Finite.mem_toFinset _).mpr (Set.mem_range_self x))⟩

private abbrev q3 (P : Type) [Group P] : Rep.{0} ℤ P ⥤ Type :=
  Rep.RepToAction ℤ P ⋙ Action.forget (ModuleCat ℤ) P ⋙ forget (ModuleCat ℤ)

private lemma q4 (P : Type) [Group P] [TopologicalSpace P]
    (J : Type) [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (discreteAction.{0} P).ι where
  preservesColimit {K} := by
    let I := (discreteAction.{0} P).ι
    let c := colimit.cocone (K ⋙ I)
    have hc : IsColimit c := colimit.isColimit _
    let U := q3 P
    have hcU : IsColimit (U.mapCocone c) := isColimitOfPreserves U hc
    have hp : discreteAction.{0} P c.pt := by
      intro a
      obtain ⟨j, b, hb⟩ := Types.jointly_surjective_of_isColimit hcU a
      change (c.ι.app j).hom b = a at hb
      subst a
      have heq : (fun g : P => c.pt.ρ g ((c.ι.app j).hom b)) =
          (fun g : P => (c.ι.app j).hom ((K.obj j).obj.ρ g b)) :=
        funext fun g => (Rep.hom_comm_apply (c.ι.app j) g b).symm
      rw [heq]
      exact ((K.obj j).property b).comp (c.ι.app j).hom
    let d : Cocone K :=
      Cocone.mk ⟨c.pt, hp⟩
        { app := fun j => ObjectProperty.homMk (c.ι.app j)
          naturality := by
            intro i j f
            apply ObjectProperty.hom_ext
            change (K ⋙ I).map f ≫ c.ι.app j = c.ι.app i ≫ 𝟙 c.pt
            exact (c.w f).trans (Category.comp_id _).symm }
    have hcd : IsColimit (I.mapCocone d) := hc
    exact preservesColimit_of_preserves_colimit_cocone (isColimitOfReflects I hcd) hcd

private noncomputable def q5 (P : Type) [Group P]
    [TopologicalSpace P] [ContinuousMul P] :
    (discreteAction.{0} P).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ where
  obj := continuousComplex
  map := continuousComplexMap
  map_id A := by
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    exact LocallyConstant.ext fun _ => rfl
  map_comp f g := by
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    exact LocallyConstant.ext fun _ => rfl

private lemma q6 (P : Type) [Group P] [TopologicalSpace P]
    [ContinuousMul P] [CompactSpace P] (q : ℕ)
    (J : Type) [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J
      (q5 P ⋙ HomologicalComplex.eval _ (.up ℕ) q) where
  preservesColimit {K} := ⟨fun {c} hc => ⟨by
    let E := q5 P ⋙ HomologicalComplex.eval _ (.up ℕ) q
    let U := (discreteAction.{0} P).ι ⋙ q3 P
    letI := q4 P J
    have hcU : IsColimit (U.mapCocone c) := isColimitOfPreserves U hc
    let V := forget (ModuleCat ℤ)
    letI : ReflectsColimit (K ⋙ E) V := reflectsColimit_of_reflectsIsomorphisms _ _
    apply isColimitOfReflects V
    exact q2 (Fin q → P) hcU⟩⟩

private lemma q7 (J : Type) [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (ShortComplex.homologyFunctor (ModuleCat.{0} ℤ)) where
  preservesColimit {F} := by
    let M := ModuleCat.{0} ℤ
    let S := (ShortComplex.FunctorEquivalence.inverse J M).obj F
    let H := ShortComplex.homologyFunctor M
    let E := evaluation J M
    let e : F ⋙ H ≅ S.homology := NatIso.ofComponents
      (fun j => S.mapHomologyIso (E.obj j)) (by
        intro i j f
        change ShortComplex.homologyMap (S.mapNatTrans (E.map f)) ≫
          (S.mapHomologyIso (E.obj j)).hom = (S.mapHomologyIso (E.obj i)).hom ≫
            (E.map f).app S.homology
        rw [S.homologyMap_mapNatTrans]
        simp)
    let h := (IsColimit.precomposeHomEquiv e (colimit.cocone S.homology)).symm
      (colimit.isColimit S.homology)
    refine preservesColimit_of_preserves_colimit_cocone
      (ShortComplex.isColimitColimitCocone F) (IsColimit.ofIsoColimit h ?_)
    refine Cocone.ext (S.mapHomologyIso (colim (J := J) (C := M))).symm ?_
    intro j
    change ((S.mapHomologyIso (E.obj j)).hom ≫ (colim.ι j).app S.homology) ≫
      (S.mapHomologyIso colim).inv = ShortComplex.homologyMap (S.mapNatTrans (colim.ι j))
    rw [S.homologyMap_mapNatTrans, Category.assoc]

private lemma q8 (P : Type) [Group P] [TopologicalSpace P]
    [ContinuousMul P] [CompactSpace P] (q : ℕ) :
    PreservesFilteredColimits (OMA.S_mo_370731.continuousCohomology P q) where
  preserves_filtered_colimits J _ _ := by
    let C := q5 P
    let M := ModuleCat.{0} ℤ
    let Q := HomologicalComplex.shortComplexFunctor M (.up ℕ) q
    letI : PreservesColimitsOfShape J (C ⋙ Q) := ⟨fun {K} => ⟨fun {c} hc => ⟨by
      apply ShortComplex.isColimitOfIsColimitπ
      · let p := (ComplexShape.up ℕ).prev q
        letI := q6 P p J
        exact isColimitOfPreserves (C ⋙ HomologicalComplex.eval M (.up ℕ) p) hc
      · letI := q6 P q J
        exact isColimitOfPreserves (C ⋙ HomologicalComplex.eval M (.up ℕ) q) hc
      · let r := (ComplexShape.up ℕ).next q
        letI := q6 P r J
        exact isColimitOfPreserves (C ⋙ HomologicalComplex.eval M (.up ℕ) r) hc⟩⟩⟩
    letI := q7 J
    change PreservesColimitsOfShape J ((C ⋙ Q) ⋙ ShortComplex.homologyFunctor M)
    infer_instance

theorem OMA.solution : type_of% @OMA.S_mo_370731.main := by
  intro n G hG Γ hin hindex htorsion q
  exact q8
    (ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Γ)) q
