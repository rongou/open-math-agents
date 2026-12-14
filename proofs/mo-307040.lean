import OMAStatements.S_mo_307040

-- Crux: For every universe u, endopseudofunctor T of Groupoids in u,
-- FrobeniusPseudomonad M on T, and groupoids A and B in u, the functor
-- (A ⟶ T.obj B) ⥤ (T.obj A ⟶ B) given by g ↦ T.map g ≫ ε_B
-- and β ↦ T.map₂ β ▷ ε_B is an equivalence, where ε is M.multiplication ≫ M.functional.

open CategoryTheory CategoryTheory.Functor Bicategory OMA.S_mo_307040
open scoped Pseudofunctor.StrongTrans

universe u

namespace OMA.Mo307040

variable {T : Endofunctor.{u}} (M : FrobeniusPseudomonad T)

private abbrev counit : T.comp T ⟶ identity := M.multiplication ≫ M.functional

private abbrev mapH (T : Endofunctor.{u}) (A B : Groupoids.{u}) :=
  T.toPrelaxFunctor.mapFunctor A B

private def mapPre (T : Endofunctor.{u}) {A B C : Groupoids.{u}} (f : A ⟶ B) :
    precomp C f ⋙ mapH T A C ≅ mapH T B C ⋙ precomp (T.obj C) (T.map f) :=
  NatIso.ofComponents (T.mapComp f) (fun β => T.toOplax.mapComp_naturality_right f β)

private def mapPost (T : Endofunctor.{u}) {A B C : Groupoids.{u}} (g : B ⟶ C) :
    postcomp A g ⋙ mapH T A C ≅ mapH T A B ⋙ postcomp (T.obj A) (T.map g) :=
  NatIso.ofComponents (fun f => T.mapComp f g)
    (fun β => T.toOplax.mapComp_naturality_left β g)

private def strongHom {F G : Endofunctor.{u}} (η : F ⟶ G) (A B : Groupoids.{u}) :
    mapH F A B ⋙ postcomp (F.obj A) (η.app B) ≅
      mapH G A B ⋙ precomp (G.obj B) (η.app A) :=
  NatIso.ofComponents η.naturality (fun β => η.naturality_naturality β)

private abbrev transpose (A B : Groupoids.{u}) : (A ⟶ T.obj B) ⥤ (T.obj A ⟶ B) :=
  mapH T A (T.obj B) ⋙ postcomp (T.obj A) ((counit M).app B)

private abbrev untranspose (A B : Groupoids.{u}) : (T.obj A ⟶ B) ⥤ (A ⟶ T.obj B) :=
  mapH T (T.obj A) B ⋙ precomp (T.obj B) (M.coevaluation.app A)

private def untransposeTranspose (A B : Groupoids.{u}) :
    untranspose M A B ⋙ transpose M A B ≅ 𝟭 (T.obj A ⟶ B) := by
  let c : A ⟶ T.obj (T.obj A) := M.coevaluation.app A
  let e : T.obj (T.obj B) ⟶ B := (counit M).app B
  let e' := (counit M).app (T.obj A)
  calc
    _ ≅ (mapH T (T.obj A) B ⋙ mapH T (T.obj (T.obj A)) (T.obj B)) ⋙
          (precomp (T.obj (T.obj B)) (T.map c) ⋙ postcomp (T.obj A) e) :=
      isoWhiskerRight (isoWhiskerLeft (mapH T (T.obj A) B) (mapPre T c))
        (postcomp (T.obj A) e)
    _ ≅ (mapH (T.comp T) (T.obj A) B ⋙ postcomp (T.obj (T.obj (T.obj A))) e) ⋙
          precomp B (T.map c) :=
      isoWhiskerLeft (mapH (T.comp T) (T.obj A) B) (associatorNatIsoMiddle (T.map c) e)
    _ ≅ precomp B e' ⋙ precomp B (T.map c) :=
      isoWhiskerRight (strongHom (counit M) (T.obj A) B) (precomp B (T.map c))
    _ ≅ precomp B (T.map c ≫ e') := (associatorNatIsoRight (T.map c) e' B).symm
    _ ≅ precomp B (𝟙 (T.obj A)) :=
      (precomposing (T.obj A) (T.obj A) B).mapIso (M.leftTriangle.app A)
    _ ≅ _ := leftUnitorNatIso (T.obj A) B

private def transposeUntranspose (A B : Groupoids.{u}) :
    transpose M A B ⋙ untranspose M A B ≅ 𝟭 (A ⟶ T.obj B) := by
  let c : A ⟶ T.obj (T.obj A) := M.coevaluation.app A
  let c' := M.coevaluation.app (T.obj B)
  let e : T.obj (T.obj B) ⟶ B := (counit M).app B
  calc
    _ ≅ (mapH T A (T.obj B) ⋙ mapH T (T.obj A) (T.obj (T.obj B))) ⋙
          (postcomp (T.obj (T.obj A)) (T.map e) ⋙ precomp (T.obj B) c) :=
      isoWhiskerRight (isoWhiskerLeft (mapH T A (T.obj B)) (mapPost T e))
        (precomp (T.obj B) c)
    _ ≅ (mapH (T.comp T) A (T.obj B) ⋙ precomp (T.obj (T.obj (T.obj B))) c) ⋙
          postcomp A (T.map e) :=
      isoWhiskerLeft (mapH (T.comp T) A (T.obj B)) (associatorNatIsoMiddle c (T.map e)).symm
    _ ≅ postcomp A c' ⋙ postcomp A (T.map e) :=
      isoWhiskerRight (strongHom M.coevaluation A (T.obj B)).symm (postcomp A (T.map e))
    _ ≅ postcomp A (c' ≫ T.map e) := associatorNatIsoLeft A c' (T.map e)
    _ ≅ postcomp A (𝟙 (T.obj B)) :=
      (postcomposing A (T.obj B) (T.obj B)).mapIso (M.rightTriangle.app B)
    _ ≅ _ := rightUnitorNatIso A (T.obj B)

private def homTransposition (A B : Groupoids.{u}) : (A ⟶ T.obj B) ≌ (T.obj A ⟶ B) :=
  CategoryTheory.Equivalence.mk (transpose M A B) (untranspose M A B)
    (transposeUntranspose M A B).symm (untransposeTranspose M A B)

private abbrev transposeUnitAt (A : Groupoids.{u}) : T.obj A ⟶ A :=
  (transpose M A A).obj (M.unit.app A)

private def unitTransposed (A B : Groupoids.{u}) :
    postcomp A (M.unit.app B) ⋙ transpose M A B ≅ precomp B (transposeUnitAt M A) := by
  let η : A ⟶ T.obj A := M.unit.app A
  let e : T.obj (T.obj B) ⟶ B := (counit M).app B
  calc
    _ ≅ (mapH T A B ⋙ precomp (T.obj B) η) ⋙ transpose M A B :=
      isoWhiskerRight (strongHom M.unit A B) (transpose M A B)
    _ ≅ mapH (T.comp T) A B ⋙
          (precomp (T.obj (T.obj B)) (T.map η) ⋙ postcomp (T.obj A) e) :=
      isoWhiskerLeft (mapH T A B)
        (isoWhiskerRight (mapPre T η) (postcomp (T.obj A) e))
    _ ≅ (mapH (T.comp T) A B ⋙ postcomp (T.obj (T.obj A)) e) ⋙
          precomp B (T.map η) :=
      isoWhiskerLeft (mapH (T.comp T) A B) (associatorNatIsoMiddle (T.map η) e)
    _ ≅ precomp B ((counit M).app A) ⋙ precomp B (T.map η) :=
      isoWhiskerRight (strongHom (counit M) A B) (precomp B (T.map η))
    _ ≅ precomp B (T.map η ≫ (counit M).app A) :=
      (associatorNatIsoRight (T.map η) ((counit M).app A) B).symm

private abbrev point : Groupoids.{u} := Grpd.of (Discrete PUnit.{u+1})

private abbrev star : point.{u} := Discrete.mk PUnit.unit

private def evalAt {A : Groupoids.{u}} (a : A) (B : Groupoids.{u}) : (A ⟶ B) ⥤ B where
  obj f := f.hom.toFunctor.obj a
  map β := β.hom.toNatTrans.app a

private def constAt (A B : Groupoids.{u}) : B ⥤ (A ⟶ B) where
  obj b := InducedBicategory.mkHom ((Functor.const A).obj b).toCatHom
  map β := InducedBicategory.mkHom₂ ((Functor.const A).map β).toCatHom₂

private def evalEquivalence {A : Groupoids.{u}} (a : A) (B : Groupoids.{u})
    (h : ∀ x y : A, Unique (x ⟶ y)) : (A ⟶ B) ≌ B := by
  letI : Category.{u} A := Cat.str (Grpd.forgetToCat.obj A)
  letI : Category.{u} B := Cat.str (Grpd.forgetToCat.obj B)
  have homEq (x y : A) (g k : x ⟶ y) : g = k :=
    (h x y).uniq g |>.trans ((h x y).uniq k).symm
  refine CategoryTheory.Equivalence.mk (evalAt a B) (constAt A B) ?_ (Iso.refl _)
  refine NatIso.ofComponents (fun f => ?_) ?_
  · let F := f.hom.toFunctor
    have mapRoundTrip (x y : A) :
        F.map (h x y).default ≫ F.map (h y x).default = 𝟙 (F.obj x) :=
      calc
        _ = F.map ((h x y).default ≫ (h y x).default) := (F.map_comp _ _).symm
        _ = F.map (𝟙 x) := congrArg (fun k : x ⟶ x => F.map k) (homEq x x _ _)
        _ = _ := F.map_id x
    apply InducedBicategory.isoMk
    refine @Cat.Hom.isoMk A B
      (Cat.str (Grpd.forgetToCat.obj A)) (Cat.str (Grpd.forgetToCat.obj B)) _ _ ?_
    refine NatIso.ofComponents (fun (x : A) => ?_) ?_
    · exact ⟨F.map (h x a).default, F.map (h a x).default,
        mapRoundTrip x a, mapRoundTrip a x⟩
    · intro x y g
      change F.map g ≫ F.map (h y a).default = F.map (h x a).default ≫ 𝟙 _
      calc
        _ = F.map (g ≫ (h y a).default) := (F.map_comp _ _).symm
        _ = F.map (h x a).default := congrArg (fun k : x ⟶ a => F.map k) (homEq x a _ _)
        _ = _ := (Category.comp_id _).symm
  · intro f g β
    apply InducedBicategory.hom₂_ext
    apply Cat.Hom₂.ext
    ext x
    exact (β.hom.toNatTrans.naturality (h x a).default).symm

private def pointUnique (a b : point.{u}) : Unique (a ⟶ b) where
  default := Discrete.eqToHom (Subsingleton.elim a.as b.as)
  uniq _ := @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom a b) _ _

private def intoPointUnique {A : Groupoids.{u}} (f g : A ⟶ point.{u}) : Unique (f ⟶ g) where
  default := ⟨⟨{
    app := fun x => (pointUnique (f.hom.toFunctor.obj x) (g.hom.toFunctor.obj x)).default
    naturality := by
      intros
      exact @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _ }⟩⟩
  uniq β := by
    apply InducedBicategory.hom₂_ext
    apply Cat.Hom₂.ext
    ext x
    exact @Subsingleton.elim _ (Discrete.instSubsingletonDiscreteHom _ _) _ _

-- Transposition identifies the homs of T applied to the point with 2-cells into the point.
private def imagePointUnique (x y : T.obj point.{u}) : Unique (x ⟶ y) := by
  let e := (evalEquivalence star (T.obj point) pointUnique).symm.trans
    (homTransposition M point point)
  let h := e.fullyFaithfulFunctor.homEquiv (X := x) (Y := y)
  exact h.uniqueCongr.symm (intoPointUnique (e.functor.obj x) (e.functor.obj y))

private theorem unitEquivalence (X : Groupoids.{u}) :
    (M.unit.app X).hom.toFunctor.IsEquivalence := by
  let p : T.obj point.{u} := (M.unit.app point).hom.toFunctor.obj star
  let E := evalAt p X
  let F := postcomp point (M.unit.app X)
  let R := transpose M point X
  haveI : E.IsEquivalence := (evalEquivalence p X (imagePointUnique M)).isEquivalence_functor
  haveI : R.IsEquivalence := (homTransposition M point X).isEquivalence_functor
  haveI evalPointIsEquivalence : (evalAt star X).IsEquivalence :=
    (evalEquivalence star X pointUnique).isEquivalence_functor
  -- Evaluating after the transposed unit amounts to evaluating at the sole point.
  have hEval : precomp X (transposeUnitAt M point) ⋙ E = evalAt star X := by
    have hPoint : (transposeUnitAt M point).hom.toFunctor.obj p = star :=
      @Subsingleton.elim _ (inferInstance : Subsingleton (Discrete PUnit.{u+1})) _ _
    change evalAt ((transposeUnitAt M point).hom.toFunctor.obj p) X = evalAt star X
    rw [hPoint]
  have h : F ⋙ (R ⋙ E) ≅ evalAt star X :=
    (Functor.associator F R E).symm ≪≫ isoWhiskerRight (unitTransposed M point X) E ≪≫ eqToIso hEval
  haveI : (F ⋙ (R ⋙ E)).IsEquivalence := (isEquivalence_iff_of_iso h).2 evalPointIsEquivalence
  haveI : F.IsEquivalence := isEquivalence_of_comp_right F (R ⋙ E)
  haveI : (evalAt star (T.obj X)).IsEquivalence :=
    (evalEquivalence star (T.obj X) pointUnique).isEquivalence_functor
  have hComp : (F ⋙ evalAt star (T.obj X)).IsEquivalence := inferInstance
  haveI : (evalAt star X ⋙ (M.unit.app X).hom.toFunctor).IsEquivalence := hComp
  exact isEquivalence_of_comp_left (evalAt star X) _

end OMA.Mo307040

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307040.main) := by
  rintro ⟨T, M, X, h⟩
  exact h (OMA.Mo307040.unitEquivalence M X)
