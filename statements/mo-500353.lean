import Mathlib.Logic.Equiv.Defs

/-!
# MO-500353: Ind-completion functor as a left adjoint

Formalizes the universal property and adjunction of the Ind-completion functor
(Lurie, Higher Topos Theory, Prop. 5.3.5.10 and Prop. 5.4.2.17):
1. Existence of an Ind-completion functor `ind : SmallCat → FilteredCocompleteCat`
   with Yoneda embedding `y : ∀ C, Functor (liftSmallCat C) (ind C).cat`.
2. Left Kan extension `lan` along `y C` giving the adjunction
   `NatTrans (lan Φ).toFunctor Ψ ≃ NatTrans Φ (Functor.comp Ψ (y C))`,
   together with `(lan Φ) ∘ y C ≅ Φ` and `lan (Ψ ∘ y C) ≅ Ψ` for all
   filtered-colimit-preserving functors `Ψ`.
3. Compactness of every representable `(y C).obj c` in `(ind C).cat`.
4. Non-preservation of sequential colimits when forgetting filtered-cocompleteness:
   for finite chains `finChain (n + 1)` with colimit `natChain`, each
   `ind (finChain (n + 1))` is equivalent to `liftSmallCat (finChain (n + 1))`
   and `natChain` has no terminal object, whereas `(ind natChain).cat` does.
-/

namespace OMA.S_mo_500353

structure SmallCat where
  Obj : Type 0
  Hom : Obj → Obj → Type 0
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp h (comp g f) = comp (comp h g) f

structure Cat where
  Obj : Type 1
  Hom : Obj → Obj → Type 0
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp h (comp g f) = comp (comp h g) f

def liftSmallCat (C : SmallCat) : Cat where
  Obj := ULift.{1, 0} C.Obj
  Hom x y := C.Hom x.down y.down
  id x := C.id x.down
  comp f g := C.comp f g
  id_comp f := C.id_comp f
  comp_id f := C.comp_id f
  assoc h g f := C.assoc h g f

structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {x y : C.Obj}, C.Hom x y → D.Hom (obj x) (obj y)
  map_id : ∀ x : C.Obj, map (C.id x) = D.id (obj x)
  map_comp : ∀ {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y),
    map (C.comp g f) = D.comp (map g) (map f)

def Functor.comp {C D E : Cat} (G : Functor D E) (F : Functor C D) : Functor C E where
  obj x := G.obj (F.obj x)
  map f := G.map (F.map f)
  map_id x := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

structure NatTrans {C D : Cat} (F G : Functor C D) where
  app : ∀ x : C.Obj, D.Hom (F.obj x) (G.obj x)
  naturality : ∀ {x y : C.Obj} (f : C.Hom x y),
    D.comp (G.map f) (app x) = D.comp (app y) (F.map f)

structure FunctorIso {C D : Cat} (F G : Functor C D) where
  hom : NatTrans F G
  inv : NatTrans G F
  hom_inv : ∀ x : C.Obj, D.comp (inv.app x) (hom.app x) = D.id (F.obj x)
  inv_hom : ∀ x : C.Obj, D.comp (hom.app x) (inv.app x) = D.id (G.obj x)

structure CatEquiv (C D : Cat) where
  toFun : Functor C D
  invFun : Functor D C
  unitIso : FunctorIso (Functor.comp invFun toFun)
    { obj := fun x => x
      map := fun f => f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  counitIso : FunctorIso (Functor.comp toFun invFun)
    { obj := fun y => y
      map := fun f => f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }

def IsFiltered (I : SmallCat) : Prop :=
  Nonempty I.Obj ∧
  (∀ i j : I.Obj, ∃ k : I.Obj, Nonempty (I.Hom i k) ∧ Nonempty (I.Hom j k)) ∧
  (∀ {i j : I.Obj} (u v : I.Hom i j), ∃ (k : I.Obj) (w : I.Hom j k), I.comp w u = I.comp w v)

structure FilteredCat where
  cat : SmallCat
  filtered : IsFiltered cat

structure Diagram (I : SmallCat) (D : Cat) where
  obj : I.Obj → D.Obj
  map : ∀ {i j : I.Obj}, I.Hom i j → D.Hom (obj i) (obj j)
  map_id : ∀ i : I.Obj, map (I.id i) = D.id (obj i)
  map_comp : ∀ {i j k : I.Obj} (g : I.Hom j k) (f : I.Hom i j),
    map (I.comp g f) = D.comp (map g) (map f)

def Diagram.mapFunctor {I : SmallCat} {C D : Cat} (F : Functor C D) (G : Diagram I C) :
    Diagram I D where
  obj i := F.obj (G.obj i)
  map f := F.map (G.map f)
  map_id i := by rw [G.map_id, F.map_id]
  map_comp g f := by rw [G.map_comp, F.map_comp]

structure Cocone {I : SmallCat} {D : Cat} (F : Diagram I D) (apex : D.Obj) where
  leg : ∀ i : I.Obj, D.Hom (F.obj i) apex
  compat : ∀ {i j : I.Obj} (f : I.Hom i j), D.comp (leg j) (F.map f) = leg i

structure ColimitCocone {I : SmallCat} {D : Cat} (F : Diagram I D) where
  apex : D.Obj
  cocone : Cocone F apex
  univ : ∀ (y : D.Obj), Cocone F y ≃ D.Hom apex y
  univ_leg : ∀ (y : D.Obj) (c : Cocone F y) (i : I.Obj),
    D.comp (univ y c) (cocone.leg i) = c.leg i

structure FilteredCocompleteCat where
  cat : Cat
  colim : ∀ (I : FilteredCat) (F : Diagram I.cat cat), ColimitCocone F

def colimComparison {C D : FilteredCocompleteCat} (F : Functor C.cat D.cat)
    (I : FilteredCat) (G : Diagram I.cat C.cat) :
    D.cat.Hom (D.colim I (Diagram.mapFunctor F G)).apex (F.obj (C.colim I G).apex) :=
  (D.colim I (Diagram.mapFunctor F G)).univ (F.obj (C.colim I G).apex)
    { leg := fun i => F.map ((C.colim I G).cocone.leg i)
      compat := fun f => by
        dsimp only [Diagram.mapFunctor]
        rw [← F.map_comp, (C.colim I G).cocone.compat f] }

structure PreservesFilteredColimit {C D : FilteredCocompleteCat} (F : Functor C.cat D.cat) where
  inv : ∀ (I : FilteredCat) (G : Diagram I.cat C.cat),
    D.cat.Hom (F.obj (C.colim I G).apex) (D.colim I (Diagram.mapFunctor F G)).apex
  hom_inv : ∀ (I : FilteredCat) (G : Diagram I.cat C.cat),
    D.cat.comp (inv I G) (colimComparison F I G) = D.cat.id _
  inv_hom : ∀ (I : FilteredCat) (G : Diagram I.cat C.cat),
    D.cat.comp (colimComparison F I G) (inv I G) = D.cat.id _

structure FilteredFunctor (C D : FilteredCocompleteCat) where
  toFunctor : Functor C.cat D.cat
  preserves : PreservesFilteredColimit toFunctor

def typeCat : FilteredCocompleteCat where
  cat :=
    { Obj := Type 0
      Hom X Y := X → Y
      id _ x := x
      comp g f x := g (f x)
      id_comp _ := rfl
      comp_id _ := rfl
      assoc _ _ _ := rfl }
  colim I F :=
    { apex :=
        Quot (fun (p q : Σ i : I.cat.Obj, F.obj i) =>
          ∃ (k : I.cat.Obj) (u : I.cat.Hom p.1 k) (v : I.cat.Hom q.1 k),
            F.map u p.2 = F.map v q.2)
      cocone :=
        { leg := fun i x => Quot.mk _ ⟨i, x⟩
          compat := fun {i j} f => by
            funext x
            exact Quot.sound ⟨j, I.cat.id j, f, by rw [F.map_id]⟩ }
      univ := fun Y =>
        { toFun := fun c => Quot.lift (fun p => c.leg p.1 p.2)
            (fun ⟨i, a⟩ ⟨j, b⟩ ⟨k, u, v, h⟩ => by
              have hi := congrFun (c.compat u) a
              have hj := congrFun (c.compat v) b
              dsimp only at hi hj
              rw [← hi, ← hj, h])
          invFun := fun g =>
            { leg := fun i x => g (Quot.mk _ ⟨i, x⟩)
              compat := fun {i j} f => by
                funext x
                exact congrArg g (Quot.sound ⟨j, I.cat.id j, f, by rw [F.map_id]⟩) }
          left_inv := fun c => by
            cases c
            rfl
          right_inv := fun g => by
            funext q
            induction q using Quot.ind with
            | _ p => rfl }
      univ_leg := fun _ _ _ => rfl }

def IsCompact (C : FilteredCocompleteCat) (x : C.cat.Obj) : Prop :=
  Nonempty (PreservesFilteredColimit (C := C) (D := typeCat)
    { obj := fun y => C.cat.Hom x y
      map := fun f g => C.cat.comp f g
      map_id := fun _ => by funext g; exact C.cat.id_comp g
      map_comp := fun g f => by funext h; exact (C.cat.assoc g f h).symm })

def HasTerminal (C : Cat) : Prop :=
  ∃ t : C.Obj, ∀ x : C.Obj, Nonempty (C.Hom x t) ∧ ∀ f g : C.Hom x t, f = g

def finChain (n : Nat) : SmallCat where
  Obj := Fin (n + 1)
  Hom i j := PLift (i.val ≤ j.val)
  id i := ⟨Nat.le_refl i.val⟩
  comp g f := ⟨Nat.le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def natChain : SmallCat where
  Obj := Nat
  Hom i j := PLift (i ≤ j)
  id i := ⟨Nat.le_refl i⟩
  comp g f := ⟨Nat.le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

theorem main :
    ∃ (ind : SmallCat → FilteredCocompleteCat)
      (y : ∀ C : SmallCat, Functor (liftSmallCat C) (ind C).cat),
      (∀ (C : SmallCat) (D : FilteredCocompleteCat),
        ∃ lan : Functor (liftSmallCat C) D.cat → FilteredFunctor (ind C) D,
          (∀ (Φ : Functor (liftSmallCat C) D.cat) (Ψ : Functor (ind C).cat D.cat),
            Nonempty (NatTrans (lan Φ).toFunctor Ψ ≃ NatTrans Φ (Functor.comp Ψ (y C)))) ∧
          (∀ Φ : Functor (liftSmallCat C) D.cat,
            Nonempty (FunctorIso (Functor.comp (lan Φ).toFunctor (y C)) Φ)) ∧
          (∀ Ψ : FilteredFunctor (ind C) D,
            Nonempty (FunctorIso (lan (Functor.comp Ψ.toFunctor (y C))).toFunctor Ψ.toFunctor))) ∧
      (∀ (C : SmallCat) (c : C.Obj), IsCompact (ind C) ((y C).obj ⟨c⟩)) ∧
      ((∀ n : Nat, Nonempty (CatEquiv (liftSmallCat (finChain n)) (ind (finChain n)).cat)) ∧
        ¬ HasTerminal (liftSmallCat natChain) ∧
        HasTerminal (ind natChain).cat) := by
  sorry

end OMA.S_mo_500353
