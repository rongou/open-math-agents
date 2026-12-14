import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_425328

/-!
# Classification of Monoidal Biclosed Structures on `Cat` (Foltz–Kelly–Lair, 1980)

We formalize the classification of monoidal biclosed structures on the 1-category `SmallCat` of
small categories:
1. Both the Cartesian product `×` and the funny tensor product `□` extend to genuine monoidal
   biclosed structures `M_cart` and `M_funny` on `SmallCat`.
2. `M_cart` and `M_funny` are not strongly monoidally isomorphic over the identity functor.
3. For every monoidal biclosed structure `M` on `SmallCat`, its monoidal unit is isomorphic to the
   terminal category `terminalCat`, and `M` is strongly monoidally isomorphic over the identity
   functor to either `M_cart` or `M_funny`.
-/

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom x y → Hom y z → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id x) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id y) = f
  comp_assoc : ∀ {w x y z : Obj} (f : Hom w x) (g : Hom x y) (h : Hom y z),
    comp (comp f g) h = comp f (comp g h)

/-- A functor between small categories. -/
structure CatFunctor (A B : SmallCat) where
  obj : A.Obj → B.Obj
  map : ∀ {x y : A.Obj}, A.Hom x y → B.Hom (obj x) (obj y)
  map_id : ∀ x : A.Obj, map (A.id x) = B.id (obj x)
  map_comp : ∀ {x y z : A.Obj} (f : A.Hom x y) (g : A.Hom y z),
    map (A.comp f g) = B.comp (map f) (map g)

/-- Identity functor. -/
def CatFunctor.id (A : SmallCat) : CatFunctor A A where
  obj x := x
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of functors (diagrammatic order: `F` followed by `G`). -/
def CatFunctor.comp {A B C : SmallCat} (F : CatFunctor A B) (G : CatFunctor B C) :
    CatFunctor A C where
  obj x := G.obj (F.obj x)
  map f := G.map (F.map f)
  map_id x := by rw [F.map_id, G.map_id]
  map_comp f g := by rw [F.map_comp, G.map_comp]

/-- An isomorphism in the 1-category `SmallCat`. -/
structure CatIso (A B : SmallCat) where
  toFun : CatFunctor A B
  invFun : CatFunctor B A
  left_inv : CatFunctor.comp toFun invFun = CatFunctor.id A
  right_inv : CatFunctor.comp invFun toFun = CatFunctor.id B

/-- The terminal category `1`. -/
def terminalCat : SmallCat where
  Obj := PUnit
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The Cartesian product of two small categories. -/
def cartProd (A B : SmallCat) : SmallCat where
  Obj := A.Obj × B.Obj
  Hom p q := A.Hom p.1 q.1 × B.Hom p.2 q.2
  id p := (A.id p.1, B.id p.2)
  comp f g := (A.comp f.1 g.1, B.comp f.2 g.2)
  id_comp f := Prod.ext (A.id_comp f.1) (B.id_comp f.2)
  comp_id f := Prod.ext (A.comp_id f.1) (B.comp_id f.2)
  comp_assoc f g h := Prod.ext (A.comp_assoc f.1 g.1 h.1) (B.comp_assoc f.2 g.2 h.2)

/-- Generating steps of the funny tensor product `A □ B`: morphisms purely in `A` or purely in `B`. -/
inductive FunnyStep (A B : SmallCat) : (A.Obj × B.Obj) → (A.Obj × B.Obj) → Type
  | left {a₁ a₂ : A.Obj} (f : A.Hom a₁ a₂) (b : B.Obj) : FunnyStep A B (a₁, b) (a₂, b)
  | right (a : A.Obj) {b₁ b₂ : B.Obj} (g : B.Hom b₁ b₂) : FunnyStep A B (a, b₁) (a, b₂)

/-- Finite paths of generating steps in `A □ B`. -/
inductive FunnyPath (A B : SmallCat) : (A.Obj × B.Obj) → (A.Obj × B.Obj) → Type
  | nil {p : A.Obj × B.Obj} : FunnyPath A B p p
  | cons {p q r : A.Obj × B.Obj} : FunnyStep A B p q → FunnyPath A B q r → FunnyPath A B p r

/-- Concatenation of paths in `A □ B`. -/
def FunnyPath.append {A B : SmallCat} {p q r : A.Obj × B.Obj} :
    FunnyPath A B p q → FunnyPath A B q r → FunnyPath A B p r
  | .nil, ys => ys
  | .cons s xs, ys => .cons s (xs.append ys)

/-- Congruence relation on paths in `A □ B` enforcing functoriality in each variable separately
    (without imposing the interchange law). -/
inductive FunnyRel (A B : SmallCat) :
    ∀ {p q : A.Obj × B.Obj}, FunnyPath A B p q → FunnyPath A B p q → Prop
  | id_left (a : A.Obj) (b : B.Obj) :
      FunnyRel A B (.cons (.left (A.id a) b) .nil) .nil
  | comp_left {a₁ a₂ a₃ : A.Obj} (f : A.Hom a₁ a₂) (f' : A.Hom a₂ a₃) (b : B.Obj) :
      FunnyRel A B (.cons (.left f b) (.cons (.left f' b) .nil)) (.cons (.left (A.comp f f') b) .nil)
  | id_right (a : A.Obj) (b : B.Obj) :
      FunnyRel A B (.cons (.right a (B.id b)) .nil) .nil
  | comp_right (a : A.Obj) {b₁ b₂ b₃ : B.Obj} (g : B.Hom b₁ b₂) (g' : B.Hom b₂ b₃) :
      FunnyRel A B (.cons (.right a g) (.cons (.right a g') .nil)) (.cons (.right a (B.comp g g')) .nil)
  | append_left {p q r : A.Obj × B.Obj} (xs : FunnyPath A B p q) {ys₁ ys₂ : FunnyPath A B q r} :
      FunnyRel A B ys₁ ys₂ → FunnyRel A B (xs.append ys₁) (xs.append ys₂)
  | append_right {p q r : A.Obj × B.Obj} {xs₁ xs₂ : FunnyPath A B p q} (ys : FunnyPath A B q r) :
      FunnyRel A B xs₁ xs₂ → FunnyRel A B (xs₁.append ys) (xs₂.append ys)

/-- The funny tensor product `A □ B` of two small categories. -/
def funnyProd (A B : SmallCat) : SmallCat where
  Obj := A.Obj × B.Obj
  Hom p q := Quot (@FunnyRel A B p q)
  id _ := Quot.mk _ .nil
  comp := Quot.lift₂
    (fun xs ys => Quot.mk _ (xs.append ys))
    (fun xs _ _ h => Quot.sound (FunnyRel.append_left xs h))
    (fun _ _ ys h => Quot.sound (FunnyRel.append_right ys h))
  id_comp := Quot.ind (fun _ => rfl)
  comp_id := Quot.ind (fun xs => by
    have h : ∀ {p q} (u : FunnyPath A B p q), u.append .nil = u := by
      intro p q u
      induction u with
      | nil => rfl
      | cons s u ih => exact congrArg (FunnyPath.cons s) ih
    exact congrArg (Quot.mk _) (h xs))
  comp_assoc := fun f g h => by
    induction f using Quot.ind with | _ xs =>
    induction g using Quot.ind with | _ ys =>
    induction h using Quot.ind with | _ zs =>
    have ha : ∀ {p q r t} (u : FunnyPath A B p q) (v : FunnyPath A B q r)
        (w : FunnyPath A B r t), (u.append v).append w = u.append (v.append w) := by
      intro p q r t u v w
      induction u with
      | nil => rfl
      | cons s u ih => exact congrArg (FunnyPath.cons s) (ih v)
    exact congrArg (Quot.mk _) (ha xs ys zs)

/-- A monoidal biclosed structure on the 1-category `SmallCat` of small categories. -/
structure MonoidalBiclosedCat where
  tensor : SmallCat → SmallCat → SmallCat
  tensorMap : ∀ {A A' B B' : SmallCat},
    CatFunctor A A' → CatFunctor B B' → CatFunctor (tensor A B) (tensor A' B')
  tensorMap_id : ∀ (A B : SmallCat),
    tensorMap (CatFunctor.id A) (CatFunctor.id B) = CatFunctor.id (tensor A B)
  tensorMap_comp : ∀ {A₁ A₂ A₃ B₁ B₂ B₃ : SmallCat}
    (f₁ : CatFunctor A₁ A₂) (f₂ : CatFunctor A₂ A₃)
    (g₁ : CatFunctor B₁ B₂) (g₂ : CatFunctor B₂ B₃),
    tensorMap (CatFunctor.comp f₁ f₂) (CatFunctor.comp g₁ g₂) =
      CatFunctor.comp (tensorMap f₁ g₁) (tensorMap f₂ g₂)
  unit : SmallCat
  assoc : ∀ (A B C : SmallCat), CatIso (tensor (tensor A B) C) (tensor A (tensor B C))
  assoc_nat : ∀ {A A' B B' C C' : SmallCat}
    (f : CatFunctor A A') (g : CatFunctor B B') (h : CatFunctor C C'),
    CatFunctor.comp (tensorMap (tensorMap f g) h) (assoc A' B' C').toFun =
      CatFunctor.comp (assoc A B C).toFun (tensorMap f (tensorMap g h))
  leftUnitor : ∀ (A : SmallCat), CatIso (tensor unit A) A
  leftUnitor_nat : ∀ {A A' : SmallCat} (f : CatFunctor A A'),
    CatFunctor.comp (tensorMap (CatFunctor.id unit) f) (leftUnitor A').toFun =
      CatFunctor.comp (leftUnitor A).toFun f
  rightUnitor : ∀ (A : SmallCat), CatIso (tensor A unit) A
  rightUnitor_nat : ∀ {A A' : SmallCat} (f : CatFunctor A A'),
    CatFunctor.comp (tensorMap f (CatFunctor.id unit)) (rightUnitor A').toFun =
      CatFunctor.comp (rightUnitor A).toFun f
  pentagon : ∀ (A B C D : SmallCat),
    CatFunctor.comp (tensorMap (assoc A B C).toFun (CatFunctor.id D))
      (CatFunctor.comp (assoc A (tensor B C) D).toFun
        (tensorMap (CatFunctor.id A) (assoc B C D).toFun)) =
      CatFunctor.comp (assoc (tensor A B) C D).toFun (assoc A B (tensor C D)).toFun
  triangle : ∀ (A B : SmallCat),
    CatFunctor.comp (assoc A unit B).toFun (tensorMap (CatFunctor.id A) (leftUnitor B).toFun) =
      tensorMap (rightUnitor A).toFun (CatFunctor.id B)
  rHom : SmallCat → SmallCat → SmallCat
  rAdj : ∀ (A B C : SmallCat), CatFunctor (tensor A B) C ≃ CatFunctor A (rHom B C)
  rAdj_nat : ∀ {A₁ A₂ B C : SmallCat} (f : CatFunctor A₁ A₂) (g : CatFunctor (tensor A₂ B) C),
    rAdj A₁ B C (CatFunctor.comp (tensorMap f (CatFunctor.id B)) g) =
      CatFunctor.comp f (rAdj A₂ B C g)
  lHom : SmallCat → SmallCat → SmallCat
  lAdj : ∀ (A B C : SmallCat), CatFunctor (tensor A B) C ≃ CatFunctor B (lHom A C)
  lAdj_nat : ∀ {A B₁ B₂ C : SmallCat} (f : CatFunctor B₁ B₂) (g : CatFunctor (tensor A B₂) C),
    lAdj A B₁ C (CatFunctor.comp (tensorMap (CatFunctor.id A) f) g) =
      CatFunctor.comp f (lAdj A B₂ C g)

/-- A strong monoidal isomorphism `(SmallCat, M₁) → (SmallCat, M₂)` whose underlying functor
    is the identity functor on `SmallCat`. -/
structure StrongMonoidalIsoId (M₁ M₂ : MonoidalBiclosedCat) where
  unitIso : CatIso M₁.unit M₂.unit
  tensorIso : ∀ (A B : SmallCat), CatIso (M₁.tensor A B) (M₂.tensor A B)
  tensorIso_nat : ∀ {A A' B B' : SmallCat} (f : CatFunctor A A') (g : CatFunctor B B'),
    CatFunctor.comp (M₁.tensorMap f g) (tensorIso A' B').toFun =
      CatFunctor.comp (tensorIso A B).toFun (M₂.tensorMap f g)
  assoc_coh : ∀ (A B C : SmallCat),
    CatFunctor.comp (M₁.assoc A B C).toFun
      (CatFunctor.comp (tensorIso A (M₁.tensor B C)).toFun
        (M₂.tensorMap (CatFunctor.id A) (tensorIso B C).toFun)) =
      CatFunctor.comp (M₁.tensorMap (tensorIso A B).toFun (CatFunctor.id C))
        (CatFunctor.comp (tensorIso (M₂.tensor A B) C).toFun (M₂.assoc A B C).toFun)
  leftUnitor_coh : ∀ (A : SmallCat),
    CatFunctor.comp (M₁.tensorMap unitIso.toFun (CatFunctor.id A))
      (CatFunctor.comp (tensorIso M₂.unit A).toFun (M₂.leftUnitor A).toFun) =
      (M₁.leftUnitor A).toFun
  rightUnitor_coh : ∀ (A : SmallCat),
    CatFunctor.comp (M₁.tensorMap (CatFunctor.id A) unitIso.toFun)
      (CatFunctor.comp (tensorIso A M₂.unit).toFun (M₂.rightUnitor A).toFun) =
      (M₁.rightUnitor A).toFun

theorem main :
    ∃ (M_cart M_funny : MonoidalBiclosedCat),
      (∀ A B, M_cart.tensor A B = cartProd A B) ∧
      (∀ A B, M_funny.tensor A B = funnyProd A B) ∧
      IsEmpty (StrongMonoidalIsoId M_cart M_funny) ∧
      (∀ M : MonoidalBiclosedCat,
        Nonempty (CatIso M.unit terminalCat) ∧
        (Nonempty (StrongMonoidalIsoId M M_cart) ∨
         Nonempty (StrongMonoidalIsoId M M_funny))) := by
  sorry

end OMA.S_mo_425328
