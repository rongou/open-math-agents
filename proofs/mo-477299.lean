import OMAStatements.S_mo_477299
import Mathlib.Tactic

open OMA.S_mo_477299

namespace OMA.P_mo_477299

def geomId (C : DoubleCat) : DoubleGeomMorphism C C where
  invImg := doubleFunctorId C
  dirImg := doubleFunctorId C
  adj := {
    vertAdj := {
      homEquiv := fun _ _ => Equiv.refl _
      nat_left := fun _ _ => rfl
      nat_right := fun _ _ => rfl }
    cellEquiv := fun _ _ _ _ => Equiv.refl _ }
  leftExact := ⟨⟨fun _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ h => h⟩,
    fun _ _ _ _ _ h => h⟩

def geomComp {C D E : DoubleCat} (F : DoubleGeomMorphism C D)
    (G : DoubleGeomMorphism D E) : DoubleGeomMorphism C E where
  invImg := doubleFunctorComp G.invImg F.invImg
  dirImg := doubleFunctorComp F.dirImg G.dirImg
  adj := {
    vertAdj := {
      homEquiv := fun X Y =>
        (G.adj.vertAdj.homEquiv (F.invImg.obj X) Y).trans
          (F.adj.vertAdj.homEquiv X (G.dirImg.obj Y))
      nat_left := by
        intro X' X Y f g
        exact (congrArg (F.adj.vertAdj.homEquiv X' (G.dirImg.obj Y))
          (G.adj.vertAdj.nat_left (F.invImg.vMap f) g)).trans
            (F.adj.vertAdj.nat_left f (G.adj.vertAdj.homEquiv _ _ g))
      nat_right := by
        intro X Y Y' h g
        exact (congrArg (F.adj.vertAdj.homEquiv X (G.dirImg.obj Y'))
          (G.adj.vertAdj.nat_right h g)).trans
            (F.adj.vertAdj.nat_right (G.dirImg.vMap h) (G.adj.vertAdj.homEquiv _ _ g)) }
    cellEquiv := fun u v f g =>
      (G.adj.cellEquiv (F.invImg.hMap u) v f g).trans
        (F.adj.cellEquiv u (G.dirImg.hMap v) _ _) }
  leftExact := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · exact fun T h => G.leftExact.1.1 _ (F.leftExact.1.1 T h)
    · exact fun A B P p1 p2 h => G.leftExact.1.2.1 _ _ _ _ _ (F.leftExact.1.2.1 A B P p1 p2 h)
    · exact fun u v T e h => G.leftExact.1.2.2 _ _ _ _ (F.leftExact.1.2.2 u v T e h)
    · intro A B u T p1 p2 π h
      exact G.leftExact.2 _ _ _ _ _ (F.leftExact.2 u T p1 p2 π h)

def liftF {C D : Cat} (F : CatFunctor C D) : DoubleFunctor (vertDisc C) (vertDisc D) where
  obj := F.obj
  vMap := F.map
  hMap := fun u => ⟨congrArg F.obj u.down⟩
  cMap := by
    intro A B X Y f g u v α
    change PLift (A = B) at u
    change PLift (X = Y) at v
    obtain ⟨rfl⟩ := u
    obtain ⟨rfl⟩ := v
    exact ⟨heq_of_eq (congrArg F.map (eq_of_heq α.down))⟩
  vMap_id := F.map_id
  vMap_comp := F.map_comp
  hMap_id := fun _ => rfl
  hMap_comp := fun _ _ => rfl

def liftGeom {C D : Cat} (F : CatGeomMorphism C D) :
    DoubleGeomMorphism (vertDisc C) (vertDisc D) where
  invImg := liftF F.invImg
  dirImg := liftF F.dirImg
  adj := {
    vertAdj := F.adj
    cellEquiv := by
      intro A B X Y u v f g
      change PLift (A = B) at u
      change PLift (X = Y) at v
      obtain ⟨rfl⟩ := u
      obtain ⟨rfl⟩ := v
      change PLift (HEq f g) ≃ PLift (HEq (F.adj.homEquiv A X f) (F.adj.homEquiv A X g))
      refine ⟨fun h => ⟨heq_of_eq (congrArg _ (eq_of_heq h.down))⟩,
        fun h => ⟨heq_of_eq ((F.adj.homEquiv A X).injective (eq_of_heq h.down))⟩,
        fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩ }
  leftExact := by
    refine ⟨F.leftExact, ?_⟩
    intro A B u T p1 p2 π h
    change PLift (A = B) at u
    obtain ⟨rfl⟩ := u
    change C.Ob at A T
    change C.Hom T A at p1 p2
    have hp : p1 = p2 := eq_of_heq π.down
    subst p2
    obtain ⟨s, hs, _, hu⟩ := h A (C.id A) (C.id A) ⟨HEq.rfl⟩
    change C.Hom A T at s
    change C.comp p1 s = C.id A at hs
    have hi : C.comp s p1 = C.id T := by
      have h1 : C.comp p1 (C.comp s p1) = p1 := by rw [← C.comp_assoc, hs, C.id_comp]
      obtain ⟨k, _, _, hk⟩ := h T p1 p1 ⟨HEq.rfl⟩
      exact (hk _ h1 h1).trans (hk _ (C.comp_id _) (C.comp_id _)).symm
    intro X f g α
    change D.Ob at X
    change D.Hom X (F.invImg.obj A) at f g
    have hfg : f = g := eq_of_heq α.down
    subst g
    change ∃ k, D.comp (F.invImg.map p1) k = f ∧ D.comp (F.invImg.map p1) k = f ∧ _
    have hs' : D.comp (F.invImg.map p1) (F.invImg.map s) = D.id _ := by
      rw [← F.invImg.map_comp, hs, F.invImg.map_id]
    have hi' : D.comp (F.invImg.map s) (F.invImg.map p1) = D.id _ := by
      rw [← F.invImg.map_comp, hi, F.invImg.map_id]
    have hk : D.comp (F.invImg.map p1) (D.comp (F.invImg.map s) f) = f := by
      rw [← D.comp_assoc, hs', D.id_comp]
    refine ⟨D.comp (F.invImg.map s) f, hk, hk, ?_⟩
    intro k he _
    change D.Hom X (F.invImg.obj T) at k
    change D.comp (F.invImg.map p1) k = f at he
    rw [← he, ← D.comp_assoc, hi', D.id_comp]

def copower : DoubleFunctor relDoubleCat relDoubleCat where
  obj := fun A => Bool × A
  vMap := fun f x => (x.1, f x.2)
  hMap := fun u x y => x.1 = y.1 ∧ u x.2 y.2
  cMap := fun α => ⟨fun x y h => ⟨h.1, α.down _ _ h.2⟩⟩
  vMap_id := fun _ => rfl
  vMap_comp := fun _ _ => rfl
  hMap_id := by intros; funext x y; exact propext Prod.ext_iff.symm
  hMap_comp := by
    intros A B X v u
    funext a c
    apply propext
    constructor
    · rintro ⟨h, b, hu, hv⟩
      exact ⟨(a.1,b), ⟨rfl,hu⟩, ⟨h,hv⟩⟩
    · rintro ⟨b, ⟨h,hu⟩, ⟨h',hv⟩⟩
      exact ⟨h.trans h', b.2, hu, hv⟩

noncomputable def power : DoubleFunctor relDoubleCat relDoubleCat where
  obj := fun A => Bool → A
  vMap := fun f x b => f (x b)
  hMap := fun u x y => ∀ b, u (x b) (y b)
  cMap := fun α => ⟨fun x y h b => α.down _ _ (h b)⟩
  vMap_id := fun _ => rfl
  vMap_comp := fun _ _ => rfl
  hMap_id := by intros; funext x y; exact propext ⟨fun h => funext h, fun h => congrFun h⟩
  hMap_comp := by
    classical
    intros A B X v u
    funext a c
    apply propext
    constructor
    · intro h
      exact ⟨fun b => Classical.choose (h b), fun b => (Classical.choose_spec (h b)).1,
        fun b => (Classical.choose_spec (h b)).2⟩
    · rintro ⟨b,hu,hv⟩
      exact fun i => ⟨b i, hu i, hv i⟩

noncomputable def powAdj : DoubleAdjunction copower power where
  vertAdj := {
    homEquiv := fun _ _ => {
      toFun := fun f a b => f (b,a)
      invFun := fun f x => f x.2 x.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    nat_left := fun _ _ => rfl
    nat_right := fun _ _ => rfl }
  cellEquiv := by
    intro A B X Y u v f g
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun h => ⟨fun a b hu i => h.down (i,a) (i,b) ⟨rfl,hu⟩⟩
    · exact fun h => ⟨fun a b hu => by
        rcases a with ⟨i,a⟩
        rcases b with ⟨j,b⟩
        obtain ⟨rfl,hu⟩ := hu
        exact h.down a b hu i⟩
    · intro h; cases h; rfl
    · intro h; cases h; rfl

def indiscrete : DoubleCat where
  Ob := Type
  VHom := fun A B => A → B
  HHom := fun _ _ => Unit
  Cell := fun _ _ _ _ => Unit
  vId := fun _ a => a
  vComp := fun g f a => g (f a)
  vId_comp := fun _ => rfl
  vComp_id := fun _ => rfl
  vComp_assoc := fun _ _ _ => rfl
  hId := fun _ => ()
  hComp := fun _ _ => ()
  hId_comp := fun _ => Subsingleton.elim _ _
  hComp_id := fun _ => Subsingleton.elim _ _
  hComp_assoc := fun _ _ _ => rfl
  cellVId := fun _ => ()
  cellVComp := fun _ _ => ()
  cellHId := fun _ => ()

def forgetRel : DoubleFunctor relDoubleCat indiscrete where
  obj := fun A => A
  vMap := fun f => f
  hMap := fun _ => ()
  cMap := fun _ => ()
  vMap_id := fun _ => rfl
  vMap_comp := fun _ _ => rfl
  hMap_id := fun _ => rfl
  hMap_comp := fun _ _ => rfl

end OMA.P_mo_477299

open OMA.P_mo_477299

theorem OMA.solution : type_of% @OMA.S_mo_477299.main := by
  refine ⟨⟨fun C => ⟨geomId C⟩, fun F G => ⟨geomComp F G⟩⟩,
    ⟨fun F => ⟨liftGeom F⟩, fun F => ⟨⟨vertFunctor F.invImg, vertFunctor F.dirImg,
      F.adj.vertAdj, F.leftExact.1⟩⟩⟩, ⟨?_, ⟨relDoubleCat, ⟨geomId _⟩⟩⟩,
    ⟨copower, power, ⟨powAdj⟩, ?_⟩, ⟨indiscrete, forgetRel, ?_, ?_⟩⟩
  · refine ⟨Unit, Unit, fun _ _ => True, fun _ _ => False, ?_⟩
    intro h
    exact (congrFun (congrFun h ()) ()).mp trivial
  · intro h
    have ht : IsTerminal (vertCat relDoubleCat) Unit := fun X =>
      ⟨fun _ => (), fun _ => rfl⟩
    obtain ⟨f, hf⟩ := h.1.1 Unit ht Unit
    have e := (hf (fun _ => (true, ()))).trans (hf (fun _ => (false, ()))).symm
    exact Bool.noConfusion (congrArg Prod.fst (congrFun e ()))
  · exact ⟨fun _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ h => h⟩
  · intro h
    let u : relDoubleCat.HHom Unit Unit := fun _ _ => False
    let p : relDoubleCat.VHom Empty Unit := fun x => x.elim
    have π : relDoubleCat.Cell p p (relDoubleCat.hId Empty) u := ⟨fun a => a.elim⟩
    have ht : IsTabulator relDoubleCat u Empty p p π := by
      intro X f g α
      let k : X → Empty := fun x => (α.down x x rfl).elim
      exact ⟨k, funext fun _ => rfl, funext fun _ => rfl,
        fun k' _ _ => funext fun x => (k x).elim⟩
    have ht' := h u Empty p p π ht
    obtain ⟨k,_,_,_⟩ := ht' Unit (fun _ => ()) (fun _ => ()) ()
    exact (k ()).elim
