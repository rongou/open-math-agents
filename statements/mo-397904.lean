import Mathlib.Init

/-!
# Generalized Nerve of Presheaf-Enriched Categories (MO-397904)

Let `C` be a small category, `p : C → Cat` a functor, and `P = PSh(C)` the category
of set-valued presheaves on `C` equipped with its cartesian monoidal structure.
Let `Cat_P` be the category of `P`-enriched categories, `N : Cat → P` the generalized
nerve `N(D)(a) = Fun(p(a), D)`, and `c : Cat → Cat_P` the constant-hom embedding
sending `D` to the `P`-enriched category with the same objects and constant hom-presheaves.

We formalize the existence of a generalized nerve functor `N' : Cat_P → P` together
with a left adjoint `Cfrak : P → Cat_P` such that `N' ∘ c ≅ N` naturally and
`Hom_{Cat_P}(Cfrak(X), E) ≅ Hom_P(X, N'(E))` naturally in `X ∈ P` and `E ∈ Cat_P`.
-/

namespace OMA.S_mo_397904

universe u

/-- A small category. -/
structure SmallCat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : (x : Obj) → Hom x x
  comp : {x y z : Obj} → Hom y z → Hom x y → Hom x z
  id_comp : {x y : Obj} → (f : Hom x y) → comp (id y) f = f
  comp_id : {x y : Obj} → (f : Hom x y) → comp f (id x) = f
  comp_assoc : {w x y z : Obj} → (h : Hom y z) → (g : Hom x y) → (f : Hom w x) →
    comp (comp h g) f = comp h (comp g f)

/-- A functor between small categories. -/
structure CatFunctor (A B : SmallCat.{u}) where
  obj : A.Obj → B.Obj
  map : {x y : A.Obj} → A.Hom x y → B.Hom (obj x) (obj y)
  map_id : (x : A.Obj) → map (A.id x) = B.id (obj x)
  map_comp : {x y z : A.Obj} → (g : A.Hom y z) → (f : A.Hom x y) →
    map (A.comp g f) = B.comp (map g) (map f)

/-- Composition of functors between small categories. -/
def CatFunctor.comp {A B D : SmallCat.{u}}
    (G : CatFunctor B D) (F : CatFunctor A B) : CatFunctor A D where
  obj x := G.obj (F.obj x)
  map f := G.map (F.map f)
  map_id x := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- A functor `p : C → Cat` from a small category `C` to small categories. -/
structure CatDiagram (C : SmallCat.{u}) where
  obj : C.Obj → SmallCat.{u}
  map : {a b : C.Obj} → C.Hom a b → CatFunctor (obj a) (obj b)
  map_id : (a : C.Obj) → map (C.id a) =
    { obj := fun x => x
      map := fun f => f
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map_comp : {a b d : C.Obj} → (g : C.Hom b d) → (f : C.Hom a b) →
    map (C.comp g f) = CatFunctor.comp (map g) (map f)

/-- A set-valued presheaf on a small category `C` (`P = PSh(C)`). -/
structure PSh (C : SmallCat.{u}) where
  obj : C.Obj → Type u
  map : {a b : C.Obj} → C.Hom b a → obj a → obj b
  map_id : (a : C.Obj) → (x : obj a) → map (C.id a) x = x
  map_comp : {a b d : C.Obj} → (g : C.Hom b a) → (f : C.Hom d b) → (x : obj a) →
    map (C.comp g f) x = map f (map g x)

/-- A morphism (natural transformation) of presheaves on `C`. -/
structure PShHom {C : SmallCat.{u}} (X Y : PSh.{u} C) where
  app : (a : C.Obj) → X.obj a → Y.obj a
  naturality : {a b : C.Obj} → (f : C.Hom b a) → (x : X.obj a) →
    app b (X.map f x) = Y.map f (app a x)

/-- Identity morphism of presheaves. -/
def PShHom.id {C : SmallCat.{u}} (X : PSh.{u} C) : PShHom X X where
  app _ x := x
  naturality _ _ := rfl

/-- Composition of morphisms of presheaves. -/
def PShHom.comp {C : SmallCat.{u}} {X Y Z : PSh.{u} C}
    (β : PShHom Y Z) (α : PShHom X Y) : PShHom X Z where
  app a x := β.app a (α.app a x)
  naturality f x := by rw [α.naturality, β.naturality]

/-- A category enriched over `(PSh(C), ×)` (`Cat_P`). -/
structure PEnrichedCat (C : SmallCat.{u}) where
  Obj : Type u
  Hom : Obj → Obj → PSh.{u} C
  id : (x : Obj) → (a : C.Obj) → (Hom x x).obj a
  id_nat : (x : Obj) → {a b : C.Obj} → (f : C.Hom b a) →
    (Hom x x).map f (id x a) = id x b
  comp : {x y z : Obj} → (a : C.Obj) →
    (Hom y z).obj a → (Hom x y).obj a → (Hom x z).obj a
  comp_nat : {x y z : Obj} → {a b : C.Obj} → (f : C.Hom b a) →
    (g : (Hom y z).obj a) → (h : (Hom x y).obj a) →
    (Hom x z).map f (comp a g h) = comp b ((Hom y z).map f g) ((Hom x y).map f h)
  id_comp : {x y : Obj} → (a : C.Obj) → (f : (Hom x y).obj a) →
    comp a (id y a) f = f
  comp_id : {x y : Obj} → (a : C.Obj) → (f : (Hom x y).obj a) →
    comp a f (id x a) = f
  comp_assoc : {w x y z : Obj} → (a : C.Obj) →
    (h : (Hom y z).obj a) → (g : (Hom x y).obj a) → (f : (Hom w x).obj a) →
    comp a (comp a h g) f = comp a h (comp a g f)

/-- A `PSh(C)`-enriched functor between `PSh(C)`-enriched categories. -/
structure PEnrichedFunctor {C : SmallCat.{u}} (E₁ E₂ : PEnrichedCat.{u} C) where
  obj : E₁.Obj → E₂.Obj
  map : {x y : E₁.Obj} → PShHom (E₁.Hom x y) (E₂.Hom (obj x) (obj y))
  map_id : (x : E₁.Obj) → (a : C.Obj) →
    map.app a (E₁.id x a) = E₂.id (obj x) a
  map_comp : {x y z : E₁.Obj} → (a : C.Obj) →
    (g : (E₁.Hom y z).obj a) → (f : (E₁.Hom x y).obj a) →
    map.app a (E₁.comp a g f) = E₂.comp a (map.app a g) (map.app a f)

/-- Identity `PSh(C)`-enriched functor. -/
def PEnrichedFunctor.id {C : SmallCat.{u}} (E : PEnrichedCat.{u} C) :
    PEnrichedFunctor E E where
  obj x := x
  map := PShHom.id _
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- Composition of `PSh(C)`-enriched functors. -/
def PEnrichedFunctor.comp {C : SmallCat.{u}} {E₁ E₂ E₃ : PEnrichedCat.{u} C}
    (G : PEnrichedFunctor E₂ E₃) (F : PEnrichedFunctor E₁ E₂) :
    PEnrichedFunctor E₁ E₃ where
  obj x := G.obj (F.obj x)
  map := PShHom.comp G.map F.map
  map_id x a := by
    change G.map.app a (F.map.app a (E₁.id x a)) = E₃.id (G.obj (F.obj x)) a
    rw [F.map_id, G.map_id]
  map_comp a g f := by
    change G.map.app a (F.map.app a (E₁.comp a g f)) = _
    rw [F.map_comp, G.map_comp]; rfl

/-- The generalized nerve `N : Cat → PSh(C)` given by `N(D)(a) = Fun(p(a), D)`. -/
def genNerve {C : SmallCat.{u}} (p : CatDiagram.{u} C) (D : SmallCat.{u}) : PSh.{u} C where
  obj a := CatFunctor (p.obj a) D
  map f F := CatFunctor.comp F (p.map f)
  map_id a F := by
    rw [p.map_id]
    rfl
  map_comp g f F := by
    rw [p.map_comp]
    rfl

/-- Functorial action of `N : Cat → PSh(C)` on a functor `F : D₁ → D₂`. -/
def genNerveMap {C : SmallCat.{u}} (p : CatDiagram.{u} C) {D₁ D₂ : SmallCat.{u}}
    (F : CatFunctor D₁ D₂) : PShHom (genNerve p D₁) (genNerve p D₂) where
  app _ G := CatFunctor.comp F G
  naturality _ _ := rfl

/-- The constant presheaf on `C` with value `S`. -/
def constPSh (C : SmallCat.{u}) (S : Type u) : PSh.{u} C where
  obj _ := S
  map _ s := s
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- The constant-hom embedding `c : Cat → Cat_P` sending `D` to `cD` with
    `Hom_{cD}(x, y) = const(Hom_D(x, y))`. -/
def constEnrich (C : SmallCat.{u}) (D : SmallCat.{u}) : PEnrichedCat.{u} C where
  Obj := D.Obj
  Hom x y := constPSh C (D.Hom x y)
  id x _ := D.id x
  id_nat := fun _ {_ _} _ => rfl
  comp _ g f := D.comp g f
  comp_nat _ _ _ := rfl
  id_comp _ f := D.id_comp f
  comp_id _ f := D.comp_id f
  comp_assoc _ h g f := D.comp_assoc h g f

/-- Functorial action of `c : Cat → Cat_P` on a functor `F : D₁ → D₂`. -/
def constEnrichMap (C : SmallCat.{u}) {D₁ D₂ : SmallCat.{u}}
    (F : CatFunctor D₁ D₂) : PEnrichedFunctor (constEnrich C D₁) (constEnrich C D₂) where
  obj := F.obj
  map :=
    { app := fun _ g => F.map g
      naturality := fun _ _ => rfl }
  map_id x _ := F.map_id x
  map_comp _ g f := F.map_comp g f

/-- For any small category `C` and any functor `p : C → Cat`, there exists a
    generalized nerve functor `N' : Cat_P → P` that extends `N : Cat → P` along
    `c : Cat → Cat_P` (`N' ∘ c ≅ N` naturally) and is a right adjoint
    (`Cfrak ⊣ N'` via a natural bijection `Hom_{Cat_P}(Cfrak(X), E) ≅ Hom_P(X, N'(E))`). -/
theorem main :
    ∀ (C : SmallCat.{u}) (p : CatDiagram.{u} C),
    ∃ (N'Obj : PEnrichedCat.{u} C → PSh.{u} C)
      (N'Map : {E₁ E₂ : PEnrichedCat.{u} C} →
        PEnrichedFunctor E₁ E₂ → PShHom (N'Obj E₁) (N'Obj E₂))
      (CObj : PSh.{u} C → PEnrichedCat.{u} C)
      (CMap : {X Y : PSh.{u} C} →
        PShHom X Y → PEnrichedFunctor (CObj X) (CObj Y))
      (isoTo : (D : SmallCat.{u}) →
        PShHom (N'Obj (constEnrich C D)) (genNerve p D))
      (isoInv : (D : SmallCat.{u}) →
        PShHom (genNerve p D) (N'Obj (constEnrich C D)))
      (toRight : {X : PSh.{u} C} → {E : PEnrichedCat.{u} C} →
        PEnrichedFunctor (CObj X) E → PShHom X (N'Obj E))
      (toLeft : {X : PSh.{u} C} → {E : PEnrichedCat.{u} C} →
        PShHom X (N'Obj E) → PEnrichedFunctor (CObj X) E),
      -- Functoriality of N' : Cat_P → P
      (∀ E, N'Map (PEnrichedFunctor.id E) = PShHom.id (N'Obj E)) ∧
      (∀ {E₁ E₂ E₃} (G : PEnrichedFunctor E₂ E₃) (F : PEnrichedFunctor E₁ E₂),
        N'Map (PEnrichedFunctor.comp G F) = PShHom.comp (N'Map G) (N'Map F)) ∧
      -- Functoriality of Cfrak : P → Cat_P
      (∀ X, CMap (PShHom.id X) = PEnrichedFunctor.id (CObj X)) ∧
      (∀ {X Y Z} (β : PShHom Y Z) (α : PShHom X Y),
        CMap (PShHom.comp β α) = PEnrichedFunctor.comp (CMap β) (CMap α)) ∧
      -- Natural isomorphism N' ∘ c ≅ N
      (∀ D, PShHom.comp (isoInv D) (isoTo D) = PShHom.id (N'Obj (constEnrich C D))) ∧
      (∀ D, PShHom.comp (isoTo D) (isoInv D) = PShHom.id (genNerve p D)) ∧
      (∀ {D₁ D₂} (F : CatFunctor D₁ D₂),
        PShHom.comp (genNerveMap p F) (isoTo D₁) =
          PShHom.comp (isoTo D₂) (N'Map (constEnrichMap C F))) ∧
      -- Adjunction Cfrak ⊣ N' (bijection + naturality in X and E)
      (∀ {X E} (η : PShHom X (N'Obj E)), toRight (toLeft η) = η) ∧
      (∀ {X E} (Φ : PEnrichedFunctor (CObj X) E), toLeft (toRight Φ) = Φ) ∧
      (∀ {X Y E} (f : PShHom X Y) (Φ : PEnrichedFunctor (CObj Y) E),
        toRight (PEnrichedFunctor.comp Φ (CMap f)) = PShHom.comp (toRight Φ) f) ∧
      (∀ {X E₁ E₂} (G : PEnrichedFunctor E₁ E₂) (Φ : PEnrichedFunctor (CObj X) E₁),
        toRight (PEnrichedFunctor.comp G Φ) = PShHom.comp (N'Map G) (toRight Φ)) := by
  sorry

end OMA.S_mo_397904
