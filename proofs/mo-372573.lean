import OMAStatements.S_mo_372573

open CategoryTheory OMA.S_mo_372573

namespace OMA.P_mo_372573

universe u v

variable {C D K : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} K]

lemma ih_ext {F G : C ⥤ D} {X Y : Inserter F G} (f g : X ⟶ Y)
    (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

lemma ich_ext {F G : C ⥤ D} {X Y : InserterCone (K := K) F G} (f g : X ⟶ Y)
    (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

lemma emh_ext {T : Monad C} {X Y : EMCone (K := K) T} (f g : X ⟶ Y)
    (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

def toAlg (T : Monad C) : E2 T ⥤ T.Algebra where
  obj X := ⟨X.obj.obj.obj, X.obj.obj.cell, X.obj.eq.symm, X.eq⟩
  map f := ⟨f.hom, f.comm.symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def fromAlg (T : Monad C) : T.Algebra ⥤ E2 T where
  obj X := ⟨⟨⟨X.A, X.a⟩, X.unit.symm⟩, X.assoc⟩
  map f := ⟨f.f, f.h.symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def algEquiv (T : Monad C) : E2 T ≌ T.Algebra :=
  CategoryTheory.Equivalence.mk (toAlg T) (fromAlg T) (eqToIso (by rfl)) (eqToIso (by rfl))

def insForward (F G : C ⥤ D) : (K ⥤ Inserter F G) ⥤ InserterCone (K := K) F G where
  obj H := ⟨H ⋙ Inserter.forget F G, Functor.whiskerLeft H (Inserter.univCell F G)⟩
  map f := ⟨Functor.whiskerRight f (Inserter.forget F G), by
    ext k
    exact (f.app k).comm⟩
  map_id H := by
    apply ich_ext
    rfl
  map_comp f g := by
    apply ich_ext
    ext k
    rfl

def insBackward (F G : C ⥤ D) : InserterCone (K := K) F G ⥤ (K ⥤ Inserter F G) where
  obj H :=
    { obj := fun k => ⟨H.functor.obj k, H.cell.app k⟩
      map := fun f => ⟨H.functor.map f, (H.cell.naturality f).symm⟩
      map_id := fun k => by
        apply ih_ext
        exact H.functor.map_id k
      map_comp := fun f g => by
        apply ih_ext
        exact H.functor.map_comp f g }
  map f :=
    { app := fun k => ⟨f.hom.app k, congrArg (fun t => t.app k) f.comm⟩
      naturality := fun _ _ g => by
        apply ih_ext
        exact f.hom.naturality g }
  map_id H := by ext k; rfl
  map_comp f g := by ext k; rfl

def insEquiv (F G : C ⥤ D) : (K ⥤ Inserter F G) ≌ InserterCone (K := K) F G :=
  CategoryTheory.Equivalence.mk (insForward F G) (insBackward F G) (eqToIso (by rfl)) (eqToIso (by rfl))

def eqForward {F G : C ⥤ D} (α β : F ⟶ G) :
    (K ⥤ Equifier α β) ⥤ EquifierCone (K := K) α β where
  obj H := ⟨H ⋙ Equifier.forget α β, by
    ext k
    exact (H.obj k).eq⟩
  map f := Functor.whiskerRight f (Equifier.forget α β)
  map_id H := rfl
  map_comp f g := rfl

def eqBackward {F G : C ⥤ D} (α β : F ⟶ G) :
    EquifierCone (K := K) α β ⥤ (K ⥤ Equifier α β) where
  obj H :=
    { obj := fun k => ⟨H.functor.obj k, congrArg (fun t => t.app k) H.eq⟩
      map := fun f => H.functor.map f
      map_id := H.functor.map_id
      map_comp := H.functor.map_comp }
  map f :=
    { app := fun k => f.app k
      naturality := fun _ _ g => f.naturality g }
  map_id _ := rfl
  map_comp _ _ := rfl

def eqEquiv {F G : C ⥤ D} (α β : F ⟶ G) :
    (K ⥤ Equifier α β) ≌ EquifierCone (K := K) α β :=
  CategoryTheory.Equivalence.mk (eqForward α β) (eqBackward α β) (eqToIso (by rfl)) (eqToIso (by rfl))

def emForward (T : Monad C) : (K ⥤ T.Algebra) ⥤ EMCone (K := K) T where
  obj H :=
    { functor := H ⋙ Monad.forget T
      action :=
        { app := fun k => (H.obj k).a
          naturality := fun _ _ f => (H.map f).h }
      unit := by ext k; exact (H.obj k).unit
      assoc := by ext k; exact (H.obj k).assoc }
  map f := ⟨Functor.whiskerRight f (Monad.forget T), by
    ext k
    exact (f.app k).h.symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def emBackward (T : Monad C) : EMCone (K := K) T ⥤ (K ⥤ T.Algebra) where
  obj H :=
    { obj := fun k => ⟨H.functor.obj k, H.action.app k,
        congrArg (fun t => t.app k) H.unit, congrArg (fun t => t.app k) H.assoc⟩
      map := fun f => ⟨H.functor.map f, H.action.naturality f⟩
      map_id := fun k => by
        apply Monad.Algebra.Hom.ext
        exact H.functor.map_id k
      map_comp := fun f g => by
        apply Monad.Algebra.Hom.ext
        exact H.functor.map_comp f g }
  map f :=
    { app := fun k => ⟨f.hom.app k, (congrArg (fun t => t.app k) f.comm).symm⟩
      naturality := fun _ _ g => by
        apply Monad.Algebra.Hom.ext
        exact f.hom.naturality g }
  map_id _ := rfl
  map_comp _ _ := rfl

def emEquiv (T : Monad C) : (K ⥤ T.Algebra) ≌ EMCone (K := K) T :=
  CategoryTheory.Equivalence.mk (emForward T) (emBackward T) (eqToIso (by rfl)) (eqToIso (by rfl))

end OMA.P_mo_372573

open OMA.P_mo_372573

theorem OMA.solution : type_of% @OMA.S_mo_372573.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C _ T
    exact ⟨algEquiv T, rfl, rfl⟩
  · intro C D K _ _ _ F G
    exact ⟨insEquiv F G⟩
  · intro C D K _ _ _ F G α β
    exact ⟨eqEquiv α β⟩
  · intro C K _ _ T
    exact ⟨⟨emEquiv T⟩, ⟨(algEquiv T).congrRight.trans (emEquiv T)⟩⟩
