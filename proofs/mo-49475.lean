import OMAStatements.S_mo_49475

open CategoryTheory CategoryTheory.Limits OMA.S_mo_49475

universe u

namespace OMA.Mo49475Counterexample

private abbrev Chain := Fin 3
private abbrev Ends := {x : Chain // x ≠ 1}
private abbrev Grid := Chain × Chain

/-- Collapse the grid into three levels according to the sum of the coordinates. -/
private def level (b : Grid) : Chain :=
  if b.1.val + b.2.val ≤ 1 then 0 else if 3 ≤ b.1.val + b.2.val then 2 else 1

private abbrev Kept := {b : Grid // level b ≠ 1}

private def roundUp (c : Chain) : Ends :=
  if c = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩

private def roundDown (c : Chain) : Ends :=
  if c = 2 then ⟨2, by decide⟩ else ⟨0, by decide⟩

private theorem level_monotone : Monotone level := by
  show ∀ x y : Grid, x ≤ y → level x ≤ level y
  decide

private theorem roundUp_gc : GaloisConnection roundUp (Subtype.val : Ends → Chain) := by
  show ∀ (x : Chain) (y : Ends), roundUp x ≤ y ↔ x ≤ y.val
  decide

private theorem roundDown_gc : GaloisConnection (Subtype.val : Ends → Chain) roundDown := by
  show ∀ (x : Ends) (y : Chain), x.val ≤ y ↔ x ≤ roundDown y
  decide

private abbrev Lifted (T : Type) := ULift.{u} T

private def liftOrderMap {S T : Type} (f : S → T) : Lifted.{u} S → Lifted.{u} T :=
  fun x => ⟨f x.down⟩

private theorem liftOrderMap_monotone {S T : Type} [Preorder S] [Preorder T]
    {f : S → T} (hf : Monotone f) : Monotone (liftOrderMap.{u} f) :=
  fun _ _ h => hf h

private def adjunctionOfOrder {S T : Type u} [Preorder S] [Preorder T]
    {f : S → T} {g : T → S} (hf : Monotone f) (hg : Monotone g)
    (h : GaloisConnection f g) : hf.functor ⊣ hg.functor where
  unit := { app := fun x => homOfLE (h.le_u_l x)
            naturality := by intros; apply Subsingleton.elim }
  counit := { app := fun y => homOfLE (h.l_u_le y)
              naturality := by intros; apply Subsingleton.elim }
  left_triangle_components := fun _ => Subsingleton.elim _ _
  right_triangle_components := fun _ => Subsingleton.elim _ _

private def inclusion : Cat.of (Lifted.{u} Ends) ⟶ Cat.of (Lifted.{u} Chain) :=
  (liftOrderMap_monotone.{u} roundUp_gc.monotone_u).functor.toCatHom

private def gridToChain : Cat.of (Lifted.{u} Grid) ⟶ Cat.of (Lifted.{u} Chain) :=
  (liftOrderMap_monotone.{u} level_monotone).functor.toCatHom

private def toEnds : Cat.of (Lifted.{u} Kept) ⟶ Cat.of (Lifted.{u} Ends) :=
  (liftOrderMap_monotone.{u} (f := fun b : Kept => (⟨level b.val, b.property⟩ : Ends))
    (fun _ _ h => level_monotone h)).functor.toCatHom

private def projection : Cat.of (Lifted.{u} Kept) ⟶ Cat.of (Lifted.{u} Grid) :=
  (liftOrderMap_monotone.{u} (f := (Subtype.val : Kept → Grid))
    (fun _ _ h => h)).functor.toCatHom

private theorem inclusion_admitsLeft : admitsLeftAdjoint inclusion.{u} := by
  let h := liftOrderMap_monotone.{u} roundUp_gc.monotone_l
  refine ⟨⟨h.functor, ⟨adjunctionOfOrder h
    (liftOrderMap_monotone.{u} roundUp_gc.monotone_u) ?_⟩⟩⟩
  exact fun x y => roundUp_gc x.down y.down

private theorem inclusion_admitsRight : admitsRightAdjoint inclusion.{u} := by
  let h := liftOrderMap_monotone.{u} roundDown_gc.monotone_u
  refine ⟨⟨h.functor, ⟨adjunctionOfOrder
    (liftOrderMap_monotone.{u} roundUp_gc.monotone_u) h ?_⟩⟩⟩
  exact fun x y => roundDown_gc x.down y.down

private theorem inclusion_monadic : isMonadic inclusion.{u} := by
  have hAdj : inclusion.{u}.toFunctor.IsRightAdjoint := inclusion_admitsLeft
  let hReflective : Reflective inclusion.{u}.toFunctor :=
    { L := inclusion.toFunctor.leftAdjoint
      adj := Adjunction.ofIsRightAdjoint _
      map_surjective := fun f => ⟨
        @homOfLE (Lifted.{u} Ends) _ _ _
          (@leOfHom (Lifted.{u} Chain) _ _ _ f),
        @Subsingleton.elim _ (@Preorder.subsingleton_hom (Lifted.{u} Chain) _ _ _) _ _⟩
      map_injective := fun _ =>
        @Subsingleton.elim _ (@Preorder.subsingleton_hom (Lifted.{u} Ends) _ _ _) _ _ }
  exact ⟨monadicOfReflective⟩

/-- Functors into a preorder category are determined by their object function. -/
private theorem hom_ext_of_obj {D : Cat.{u, u}} {T : Type u} [Preorder T]
    {F G : D ⟶ Cat.of T} (h : ∀ x, F.toFunctor.obj x = G.toFunctor.obj x) : F = G :=
  Cat.Hom.ext (CategoryTheory.Functor.ext h (fun x y _ =>
    @Subsingleton.elim _ (@Preorder.subsingleton_hom T _ (F.toFunctor.obj x) (F.toFunctor.obj y))
      _ _))

private theorem square_commutes :
    toEnds.{u} ≫ inclusion.{u} = projection.{u} ≫ gridToChain.{u} :=
  hom_ext_of_obj (fun _ => rfl)

private theorem cone_obj_eq (s : PullbackCone inclusion.{u} gridToChain.{u}) (x : s.pt) :
    (s.fst.toFunctor.obj x).down.val = level (s.snd.toFunctor.obj x).down :=
  congrArg (fun F => (F.toFunctor.obj x).down) s.condition

/-- Lift an arbitrary cone by retaining the second component and recording its level. -/
private def liftCone (s : PullbackCone inclusion.{u} gridToChain.{u}) :
    s.pt ⟶ Cat.of (Lifted.{u} Kept) :=
  Functor.toCatHom {
    obj := fun x => ⟨⟨(s.snd.toFunctor.obj x).down, fun h =>
      (s.fst.toFunctor.obj x).down.property ((cone_obj_eq s x).trans h)⟩⟩
    map := fun f => homOfLE (@leOfHom (Lifted.{u} Grid) _ _ _ (s.snd.toFunctor.map f))
    map_id := fun _ => Subsingleton.elim _ _
    map_comp := fun _ _ => Subsingleton.elim _ _ }

private theorem square_isPullback :
    IsPullback toEnds.{u} projection.{u} inclusion.{u} gridToChain.{u} := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk square_commutes liftCone ?_ ?_ ?_)
  · intro s
    apply hom_ext_of_obj
    intro x
    exact ULift.ext _ _ (Subtype.ext (cone_obj_eq s x).symm)
  · intro s
    exact hom_ext_of_obj (fun _ => rfl)
  · intro s m _ hm
    apply hom_ext_of_obj
    intro x
    refine ULift.ext _ _ (Subtype.ext ?_)
    exact congrArg (fun F => (F.toFunctor.obj x).down) hm

private def center : Grid := (1, 1)
private def upperA : Kept := ⟨(1, 2), by decide⟩
private def upperB : Kept := ⟨(2, 1), by decide⟩
private def lowerA : Kept := ⟨(1, 0), by decide⟩
private def lowerB : Kept := ⟨(0, 1), by decide⟩

private theorem projection_no_left : ¬ admitsLeftAdjoint projection.{u} := by
  rintro ⟨L, ⟨adj⟩⟩
  let p := (L.obj (ULift.up center)).down
  have hCenter : center ≤ p.val :=
    @leOfHom (Lifted.{u} Grid) _ _ _ (adj.unit.app (ULift.up center))
  have hUpper (q : Kept) (h : center ≤ q.val) : p ≤ q :=
    @leOfHom (Lifted.{u} Kept) _ _ _ ((adj.homEquiv (ULift.up center) (ULift.up q)).symm
      (@homOfLE (Lifted.{u} Grid) _ _ _ h))
  have hA := hUpper upperA (by decide)
  have hB := hUpper upperB (by decide)
  have hp : p.val = center :=
    Prod.ext (le_antisymm hA.1 hCenter.1) (le_antisymm hB.2 hCenter.2)
  exact p.property (show level p.val = 1 by rw [hp]; rfl)

private theorem projection_no_right : ¬ admitsRightAdjoint projection.{u} := by
  rintro ⟨R, ⟨adj⟩⟩
  let p := (R.obj (ULift.up center)).down
  have hCenter : p.val ≤ center :=
    @leOfHom (Lifted.{u} Grid) _ _ _ (adj.counit.app (ULift.up center))
  have hLower (q : Kept) (h : q.val ≤ center) : q ≤ p :=
    @leOfHom (Lifted.{u} Kept) _ _ _ ((adj.homEquiv (ULift.up q) (ULift.up center))
      (@homOfLE (Lifted.{u} Grid) _ _ _ h))
  have hA := hLower lowerA (by decide)
  have hB := hLower lowerB (by decide)
  have hp : p.val = center :=
    Prod.ext (le_antisymm hCenter.1 hA.1) (le_antisymm hCenter.2 hB.2)
  exact p.property (show level p.val = 1 by rw [hp]; rfl)

private theorem singleton_cover_iff {P : MorphismProperty Cat.{u, u}}
    {J : Pretopology Cat.{u, u}}
    (hJ : ∀ (X : Cat.{u, u}) (S : Presieve X),
      S ∈ J X ↔ ∃ (Y : Cat.{u, u}) (f : Y ⟶ X), S = Presieve.singleton f ∧ P f)
    {X Y : Cat.{u, u}} (f : Y ⟶ X) : Presieve.singleton f ∈ J X ↔ P f := by
  constructor
  · intro h
    obtain ⟨Z, g, heq, hg⟩ := (hJ X _).mp h
    have hmem : Presieve.singleton g f := heq ▸ Presieve.singleton_self f
    cases hmem
    exact hg
  · intro h
    exact (hJ X _).mpr ⟨Y, f, rfl, h⟩

private theorem pullback_snd_mem {P : MorphismProperty Cat.{u, u}}
    (h : FormsSingletonPretopology P)
    {X Y Z : Cat.{u, u}} {f : Y ⟶ X} (g : Z ⟶ X) (hf : P f) :
    P (pullback.snd f g) := by
  obtain ⟨J, hJ⟩ := h
  have hcover := J.pullbacks g _ ((singleton_cover_iff hJ f).mpr hf)
  rw [Presieve.pullback_singleton] at hcover
  exact (singleton_cover_iff hJ _).mp hcover

private theorem chosen_projection_no_left :
    ¬ admitsLeftAdjoint (pullback.snd inclusion.{u} gridToChain.{u}) := by
  intro h
  let e := square_isPullback.{u}.isoPullback
  have he : e.hom.toFunctor.IsEquivalence := (Cat.equivOfIso e).isEquivalence_functor
  have hcomp : (e.hom.toFunctor ⋙ (pullback.snd inclusion gridToChain).toFunctor).IsRightAdjoint :=
    (Functor.isRightAdjoint_comp_iff_right _ _).mpr h
  exact projection_no_left (square_isPullback.isoPullback_hom_snd ▸ hcomp)

private theorem chosen_projection_no_right :
    ¬ admitsRightAdjoint (pullback.snd inclusion.{u} gridToChain.{u}) := by
  intro h
  let e := square_isPullback.{u}.isoPullback
  have he : e.hom.toFunctor.IsEquivalence := (Cat.equivOfIso e).isEquivalence_functor
  have hcomp : (e.hom.toFunctor ⋙ (pullback.snd inclusion gridToChain).toFunctor).IsLeftAdjoint :=
    (Functor.isLeftAdjoint_comp_iff_right _ _).mpr h
  exact projection_no_right (square_isPullback.isoPullback_hom_snd ▸ hcomp)

private theorem no_left_pretopology : ¬ FormsSingletonPretopology admitsLeftAdjoint.{u} :=
  fun h => chosen_projection_no_left (pullback_snd_mem h gridToChain inclusion_admitsLeft)

private theorem no_right_pretopology : ¬ FormsSingletonPretopology admitsRightAdjoint.{u} :=
  fun h => chosen_projection_no_right (pullback_snd_mem h gridToChain inclusion_admitsRight)

private theorem no_union_pretopology :
    ¬ FormsSingletonPretopology (admitsLeftAdjoint.{u} ⊔ admitsRightAdjoint.{u}) := by
  intro h
  have hs := pullback_snd_mem h gridToChain
    (show (admitsLeftAdjoint ⊔ admitsRightAdjoint) inclusion from Or.inl inclusion_admitsLeft)
  exact hs.elim chosen_projection_no_left chosen_projection_no_right

private theorem no_monadic_pretopology : ¬ FormsSingletonPretopology isMonadic.{u} := by
  intro h
  obtain ⟨hMonadic⟩ := pullback_snd_mem h gridToChain inclusion_monadic
  exact chosen_projection_no_left (monadicAdjunction _).isRightAdjoint

end OMA.Mo49475Counterexample

open OMA.Mo49475Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_49475.main) :=
  fun h => h.elim no_left_pretopology (fun h' => h'.elim no_right_pretopology
    (fun h'' => h''.elim no_union_pretopology no_monadic_pretopology))
