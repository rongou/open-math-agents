import Mathlib.Logic.Equiv.Defs

/-!
# Equivalences of Enriched Structures from an Adjunction of Closed Monoidal Categories
(MathOverflow 504502)

Given a strong monoidal functor `α : V → W` with right adjoint `β : W → V` into a closed
monoidal category `W`:
1. `β` acquires a canonical (doctrinal) lax monoidal structure, inducing the transfer of
   enrichment `τ_β (W_self)` of the self-enrichment `W_self` of `W`; on the other hand,
   the `V`-tensoring `v ⊙ x := α(v) ⊗ x` exhibits `W` as a `V`-enriched category `W_α`.
   We state that `τ_β (W_self)` and `W_α` exist and coincide strictly (hence are isomorphic
   as `V`-enriched categories via the identity on objects and hom-objects).
2. For any small category `K`, the functor category `Fun(K, Cat)` is Cartesian closed,
   `const_K ⊣ lim_K` is a strong monoidal adjunction, and `τ_{lim_K} (Fun(K, Cat)_self)`
   is isomorphic as a `Cat`-enriched category (2-category) to the usual 2-category of
   functors `K → Cat`, natural transformations, and modifications, via the canonical
   evaluation isomorphism.
3. Specializing to the walking arrow `K = Δ¹`, `const_{Δ¹} ⊣ d₁` (evaluation at the initial
   object `0 ∈ Δ¹`), and `τ_{d₁} (Fun(Δ¹, Cat)_self)` recovers the usual 2-category
   `Fun(Δ¹, Cat)`.
-/

namespace OMA.S_mo_504502

universe u

/-- A locally small category (objects in `Type (u + 1)`, morphisms in `Type u`). -/
structure Cat where
  Obj : Type (u + 1)
  Hom : Obj → Obj → Type u
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- An isomorphism in a locally small category `C`. -/
structure Iso (C : Cat.{u}) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv_id : C.comp hom inv = C.id X
  inv_hom_id : C.comp inv hom = C.id Y

/-- The identity isomorphism on an object `X`. -/
def Iso.refl (C : Cat.{u}) (X : C.Obj) : Iso C X X where
  hom := C.id X
  inv := C.id X
  hom_inv_id := C.id_comp (C.id X)
  inv_hom_id := C.id_comp (C.id X)

/-- A functor between locally small categories `C` and `D`. -/
structure Func (C D : Cat.{u}) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- An adjunction `α ⊣ β` given by unit and counit satisfying the triangle identities. -/
structure Adjunction {V W : Cat.{u}} (α : Func V W) (β : Func W V) where
  unit : ∀ X : V.Obj, V.Hom X (β.obj (α.obj X))
  unit_nat : ∀ {X Y : V.Obj} (f : V.Hom X Y),
    V.comp f (unit Y) = V.comp (unit X) (β.map (α.map f))
  counit : ∀ A : W.Obj, W.Hom (α.obj (β.obj A)) A
  counit_nat : ∀ {A B : W.Obj} (g : W.Hom A B),
    W.comp (α.map (β.map g)) (counit B) = W.comp (counit A) g
  left_triangle : ∀ X : V.Obj,
    W.comp (α.map (unit X)) (counit (α.obj X)) = W.id (α.obj X)
  right_triangle : ∀ A : W.Obj,
    V.comp (unit (β.obj A)) (β.map (counit A)) = V.id (β.obj A)

/-- A locally small monoidal category. -/
structure MonoidalCat extends Cat.{u} where
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {X₁ X₂ Y₁ Y₂ : Obj}, Hom X₁ X₂ → Hom Y₁ Y₂ → Hom (tensorObj X₁ Y₁) (tensorObj X₂ Y₂)
  tensor_id : ∀ (X Y : Obj), tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Obj}
    (f₁ : Hom X₁ X₂) (f₂ : Hom X₂ X₃) (g₁ : Hom Y₁ Y₂) (g₂ : Hom Y₂ Y₃),
    tensorHom (comp f₁ f₂) (comp g₁ g₂) = comp (tensorHom f₁ g₁) (tensorHom f₂ g₂)
  unitObj : Obj
  assoc : ∀ X Y Z : Obj, Iso toCat (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  assoc_nat : ∀ {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Obj}
    (f : Hom X₁ X₂) (g : Hom Y₁ Y₂) (h : Hom Z₁ Z₂),
    comp (tensorHom (tensorHom f g) h) (assoc X₂ Y₂ Z₂).hom =
      comp (assoc X₁ Y₁ Z₁).hom (tensorHom f (tensorHom g h))
  leftUnitor : ∀ X : Obj, Iso toCat (tensorObj unitObj X) X
  leftUnitor_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp (tensorHom (id unitObj) f) (leftUnitor Y).hom = comp (leftUnitor X).hom f
  rightUnitor : ∀ X : Obj, Iso toCat (tensorObj X unitObj) X
  rightUnitor_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp (tensorHom f (id unitObj)) (rightUnitor Y).hom = comp (rightUnitor X).hom f
  pentagon : ∀ W X Y Z : Obj,
    comp (tensorHom (assoc W X Y).hom (id Z))
      (comp (assoc W (tensorObj X Y) Z).hom (tensorHom (id W) (assoc X Y Z).hom)) =
    comp (assoc (tensorObj W X) Y Z).hom (assoc W X (tensorObj Y Z)).hom
  triangle : ∀ X Y : Obj,
    comp (assoc X unitObj Y).hom (tensorHom (id X) (leftUnitor Y).hom) =
      tensorHom (rightUnitor X).hom (id Y)

/-- A right-closed structure on a monoidal category `W`: right adjoints `[X, -]` to `(-) ⊗ X`. -/
structure ClosedStructure (W : MonoidalCat.{u}) where
  ihom : W.Obj → W.Obj → W.Obj
  ev : ∀ X Y : W.Obj, W.Hom (W.tensorObj (ihom X Y) X) Y
  curry : ∀ {Z X Y : W.Obj}, W.Hom (W.tensorObj Z X) Y → W.Hom Z (ihom X Y)
  curry_ev : ∀ {Z X Y : W.Obj} (f : W.Hom (W.tensorObj Z X) Y),
    W.comp (W.tensorHom (curry f) (W.id X)) (ev X Y) = f
  curry_unique : ∀ {Z X Y : W.Obj} (f : W.Hom (W.tensorObj Z X) Y) (g : W.Hom Z (ihom X Y)),
    W.comp (W.tensorHom g (W.id X)) (ev X Y) = f → g = curry f

/-- A strong monoidal structure on a functor `α : V → W`. -/
structure StrongMonoidalStructure (V W : MonoidalCat.{u}) (α : Func V.toCat W.toCat) where
  eps : Iso W.toCat W.unitObj (α.obj V.unitObj)
  mu : ∀ X Y : V.Obj,
    Iso W.toCat (W.tensorObj (α.obj X) (α.obj Y)) (α.obj (V.tensorObj X Y))
  mu_nat : ∀ {X₁ X₂ Y₁ Y₂ : V.Obj} (f : V.Hom X₁ X₂) (g : V.Hom Y₁ Y₂),
    W.comp (W.tensorHom (α.map f) (α.map g)) (mu X₂ Y₂).hom =
      W.comp (mu X₁ Y₁).hom (α.map (V.tensorHom f g))
  mu_assoc : ∀ X Y Z : V.Obj,
    W.comp (W.tensorHom (mu X Y).hom (W.id (α.obj Z)))
      (W.comp (mu (V.tensorObj X Y) Z).hom (α.map (V.assoc X Y Z).hom)) =
    W.comp (W.assoc (α.obj X) (α.obj Y) (α.obj Z)).hom
      (W.comp (W.tensorHom (W.id (α.obj X)) (mu Y Z).hom) (mu X (V.tensorObj Y Z)).hom)
  mu_left_unit : ∀ X : V.Obj,
    W.comp (W.tensorHom eps.hom (W.id (α.obj X)))
      (W.comp (mu V.unitObj X).hom (α.map (V.leftUnitor X).hom)) =
    (W.leftUnitor (α.obj X)).hom
  mu_right_unit : ∀ X : V.Obj,
    W.comp (W.tensorHom (W.id (α.obj X)) eps.hom)
      (W.comp (mu X V.unitObj).hom (α.map (V.rightUnitor X).hom)) =
    (W.rightUnitor (α.obj X)).hom

/-- A lax monoidal structure on a functor `β : W → V`. -/
structure LaxMonoidalStructure (W V : MonoidalCat.{u}) (β : Func W.toCat V.toCat) where
  eps : V.Hom V.unitObj (β.obj W.unitObj)
  mu : ∀ A B : W.Obj,
    V.Hom (V.tensorObj (β.obj A) (β.obj B)) (β.obj (W.tensorObj A B))
  mu_nat : ∀ {A₁ A₂ B₁ B₂ : W.Obj} (f : W.Hom A₁ A₂) (g : W.Hom B₁ B₂),
    V.comp (V.tensorHom (β.map f) (β.map g)) (mu A₂ B₂) =
      V.comp (mu A₁ B₁) (β.map (W.tensorHom f g))
  mu_assoc : ∀ A B C : W.Obj,
    V.comp (V.tensorHom (mu A B) (V.id (β.obj C)))
      (V.comp (mu (W.tensorObj A B) C) (β.map (W.assoc A B C).hom)) =
    V.comp (V.assoc (β.obj A) (β.obj B) (β.obj C)).hom
      (V.comp (V.tensorHom (V.id (β.obj A)) (mu B C)) (mu A (W.tensorObj B C)))
  mu_left_unit : ∀ A : W.Obj,
    V.comp (V.tensorHom eps (V.id (β.obj A)))
      (V.comp (mu W.unitObj A) (β.map (W.leftUnitor A).hom)) =
    (V.leftUnitor (β.obj A)).hom
  mu_right_unit : ∀ A : W.Obj,
    V.comp (V.tensorHom (V.id (β.obj A)) eps)
      (V.comp (mu A W.unitObj) (β.map (W.rightUnitor A).hom)) =
    (V.rightUnitor (β.obj A)).hom

/-- A `V`-enriched category structure on a fixed object type `Obj` and hom-object family `Hom`. -/
structure EnrichedStructure (V : MonoidalCat.{u}) (Obj : Type (u + 1)) (Hom : Obj → Obj → V.Obj) where
  id : ∀ X : Obj, V.Hom V.unitObj (Hom X X)
  comp : ∀ X Y Z : Obj, V.Hom (V.tensorObj (Hom Y Z) (Hom X Y)) (Hom X Z)
  comp_assoc : ∀ W X Y Z : Obj,
    V.comp (V.tensorHom (comp X Y Z) (V.id (Hom W X))) (comp W X Z) =
      V.comp (V.assoc (Hom Y Z) (Hom X Y) (Hom W X)).hom
        (V.comp (V.tensorHom (V.id (Hom Y Z)) (comp W X Y)) (comp W Y Z))
  left_unit : ∀ X Y : Obj,
    V.comp (V.tensorHom (id Y) (V.id (Hom X Y))) (comp X Y Y) = (V.leftUnitor (Hom X Y)).hom
  right_unit : ∀ X Y : Obj,
    V.comp (V.tensorHom (V.id (Hom X Y)) (id X)) (comp X X Y) = (V.rightUnitor (Hom X Y)).hom

/-- A bijection between two types. -/
structure Bijection (α β : Type (u + 1)) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x : α, invFun (toFun x) = x
  right_inv : ∀ y : β, toFun (invFun y) = y

/-- The identity bijection on a type. -/
def Bijection.refl (α : Type (u + 1)) : Bijection α α where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- An isomorphism of `V`-enriched categories. -/
structure EnrichedIso {V : MonoidalCat.{u}} {Obj₁ Obj₂ : Type (u + 1)}
    {Hom₁ : Obj₁ → Obj₁ → V.Obj} {Hom₂ : Obj₂ → Obj₂ → V.Obj}
    (C : EnrichedStructure V Obj₁ Hom₁) (D : EnrichedStructure V Obj₂ Hom₂) where
  objEquiv : Bijection Obj₁ Obj₂
  homIso : ∀ X Y : Obj₁, Iso V.toCat (Hom₁ X Y) (Hom₂ (objEquiv.toFun X) (objEquiv.toFun Y))
  map_id : ∀ X : Obj₁, V.comp (C.id X) (homIso X X).hom = D.id (objEquiv.toFun X)
  map_comp : ∀ X Y Z : Obj₁,
    V.comp (C.comp X Y Z) (homIso X Z).hom =
      V.comp (V.tensorHom (homIso Y Z).hom (homIso X Y).hom)
        (D.comp (objEquiv.toFun X) (objEquiv.toFun Y) (objEquiv.toFun Z))

/-- Characterization of the canonical (doctrinal) lax monoidal structure on the right
adjoint `β` of a strong monoidal functor `α`. -/
def IsDoctrinalLaxMonoidal {V W : MonoidalCat.{u}} {α : Func V.toCat W.toCat}
    (sα : StrongMonoidalStructure V W α) {β : Func W.toCat V.toCat}
    (adj : Adjunction α β) (L : LaxMonoidalStructure W V β) : Prop :=
  L.eps = V.comp (adj.unit V.unitObj) (β.map sα.eps.inv) ∧
  ∀ A B : W.Obj,
    L.mu A B =
      V.comp (adj.unit (V.tensorObj (β.obj A) (β.obj B)))
        (β.map (W.comp (sα.mu (β.obj A) (β.obj B)).inv (W.tensorHom (adj.counit A) (adj.counit B))))

/-- Characterization of the canonical self-enrichment `W_self` of a closed monoidal category. -/
def IsCanonicalSelfEnrichment {W : MonoidalCat.{u}} (C : ClosedStructure W)
    (Wself : EnrichedStructure W W.Obj C.ihom) : Prop :=
  (∀ X : W.Obj,
    W.comp (W.tensorHom (Wself.id X) (W.id X)) (C.ev X X) = (W.leftUnitor X).hom) ∧
  (∀ X Y Z : W.Obj,
    W.comp (W.tensorHom (Wself.comp X Y Z) (W.id X)) (C.ev X Z) =
      W.comp (W.assoc (C.ihom Y Z) (C.ihom X Y) X).hom
        (W.comp (W.tensorHom (W.id (C.ihom Y Z)) (C.ev X Y)) (C.ev Y Z)))

/-- Characterization of the transfer of enrichment `τ_L C` along a lax monoidal functor `L`. -/
def IsTransferEnrichment {W V : MonoidalCat.{u}} {β : Func W.toCat V.toCat}
    (L : LaxMonoidalStructure W V β) {Obj : Type (u + 1)} {Hom : Obj → Obj → W.Obj}
    (C : EnrichedStructure W Obj Hom)
    (TC : EnrichedStructure V Obj (fun X Y => β.obj (Hom X Y))) : Prop :=
  (∀ X : Obj, TC.id X = V.comp L.eps (β.map (C.id X))) ∧
  (∀ X Y Z : Obj, TC.comp X Y Z = V.comp (L.mu (Hom Y Z) (Hom X Y)) (β.map (C.comp X Y Z)))

/-- Evaluation morphism `ev^α_{X,Y} : α(β([X, Y])) ⊗ X → Y` of the `V`-linear tensoring
`v ⊙ x := α(v) ⊗ x` induced by `α ⊣ β`. -/
def linearEv {V W : MonoidalCat.{u}} (C : ClosedStructure W)
    {α : Func V.toCat W.toCat} {β : Func W.toCat V.toCat}
    (adj : Adjunction α β) (X Y : W.Obj) :
    W.Hom (W.tensorObj (α.obj (β.obj (C.ihom X Y))) X) Y :=
  W.comp (W.tensorHom (adj.counit (C.ihom X Y)) (W.id X)) (C.ev X Y)

/-- Characterization of the `V`-enriched category `W_α` arising from the `V`-linear
structure `v ⊙ x := α(v) ⊗ x` on `W` via the universal property of `linearEv`. -/
def IsLinearEnrichment {V W : MonoidalCat.{u}} (C : ClosedStructure W)
    {α : Func V.toCat W.toCat} (sα : StrongMonoidalStructure V W α)
    {β : Func W.toCat V.toCat} (adj : Adjunction α β)
    (Wα : EnrichedStructure V W.Obj (fun X Y => β.obj (C.ihom X Y))) : Prop :=
  (∀ X : W.Obj,
    W.comp (W.tensorHom (α.map (Wα.id X)) (W.id X)) (linearEv C adj X X) =
      W.comp (W.tensorHom sα.eps.inv (W.id X)) (W.leftUnitor X).hom) ∧
  (∀ X Y Z : W.Obj,
    W.comp (W.tensorHom (α.map (Wα.comp X Y Z)) (W.id X)) (linearEv C adj X Z) =
      W.comp (W.tensorHom (sα.mu (β.obj (C.ihom Y Z)) (β.obj (C.ihom X Y))).inv (W.id X))
        (W.comp (W.assoc (α.obj (β.obj (C.ihom Y Z)))
            (α.obj (β.obj (C.ihom X Y))) X).hom
          (W.comp (W.tensorHom (W.id (α.obj (β.obj (C.ihom Y Z))))
              (linearEv C adj X Y))
            (linearEv C adj Y Z))))

/-! ### Part 2 & 3: `Cat`, `Fun(K, Cat)`, `lim_K`, `Δ¹`, and `d₁` -/

/-- A small category (objects and morphisms both in `Type u`). -/
structure SmallCat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- A functor between small categories. -/
structure SmallFunc (C D : SmallCat.{u}) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- A natural transformation between functors of small categories. -/
structure SmallNatTrans {C D : SmallCat.{u}} (F G : SmallFunc C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (F.map f) (app Y) = D.comp (app X) (G.map f)

/-- Identity functor on a small category. -/
def SmallFunc.id (C : SmallCat.{u}) : SmallFunc C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors between small categories. -/
def SmallFunc.comp {C D E : SmallCat.{u}} (F : SmallFunc C D) (G : SmallFunc D E) : SmallFunc C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun f g => by rw [F.map_comp, G.map_comp]

/-- Cartesian product of two small categories. -/
def prodSmallCat (C D : SmallCat.{u}) : SmallCat.{u} where
  Obj := C.Obj × D.Obj
  Hom := fun X Y => C.Hom X.1 Y.1 × D.Hom X.2 Y.2
  id := fun X => (C.id X.1, D.id X.2)
  comp := fun f g => (C.comp f.1 g.1, D.comp f.2 g.2)
  id_comp := fun f => Prod.ext (C.id_comp f.1) (D.id_comp f.2)
  comp_id := fun f => Prod.ext (C.comp_id f.1) (D.comp_id f.2)
  comp_assoc := fun f g h => Prod.ext (C.comp_assoc f.1 g.1 h.1) (D.comp_assoc f.2 g.2 h.2)

/-- Product of two functors between small categories. -/
def prodFunc {C₁ C₂ D₁ D₂ : SmallCat.{u}} (F : SmallFunc C₁ C₂) (G : SmallFunc D₁ D₂) :
    SmallFunc (prodSmallCat C₁ D₁) (prodSmallCat C₂ D₂) where
  obj := fun X => (F.obj X.1, G.obj X.2)
  map := fun f => (F.map f.1, G.map f.2)
  map_id := fun X => Prod.ext (F.map_id X.1) (G.map_id X.2)
  map_comp := fun f g => Prod.ext (F.map_comp f.1 g.1) (G.map_comp f.2 g.2)

/-- The terminal small category `1`. -/
def unitSmallCat : SmallCat.{u} where
  Obj := PUnit.{u + 1}
  Hom := fun _ _ => PUnit.{u + 1}
  id := fun _ => PUnit.unit
  comp := fun _ _ => PUnit.unit
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- The functor `1 → C` picking out an object `x` of a small category `C`. -/
def pointFunc {C : SmallCat.{u}} (x : C.Obj) : SmallFunc unitSmallCat.{u} C where
  obj := fun _ => x
  map := fun _ => C.id x
  map_id := fun _ => rfl
  map_comp := fun _ _ => (C.id_comp (C.id x)).symm

/-- The Cartesian monoidal category `Cat` of small categories and functors. -/
def catMonoidal : MonoidalCat.{u} where
  Obj := SmallCat.{u}
  Hom := fun C D => SmallFunc C D
  id := SmallFunc.id
  comp := SmallFunc.comp
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  tensorObj := prodSmallCat
  tensorHom := prodFunc
  tensor_id := fun _ _ => rfl
  tensor_comp := fun _ _ _ _ => rfl
  unitObj := unitSmallCat
  assoc := fun _ _ _ =>
    { hom := { obj := fun x => (x.1.1, (x.1.2, x.2)), map := fun f => (f.1.1, (f.1.2, f.2)),
               map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
      inv := { obj := fun x => ((x.1, x.2.1), x.2.2), map := fun f => ((f.1, f.2.1), f.2.2),
               map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  assoc_nat := fun _ _ _ => rfl
  leftUnitor := fun _ =>
    { hom := { obj := fun x => x.2, map := fun f => f.2, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
      inv := { obj := fun x => (PUnit.unit, x), map := fun f => (PUnit.unit, f),
               map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  leftUnitor_nat := fun _ => rfl
  rightUnitor := fun _ =>
    { hom := { obj := fun x => x.1, map := fun f => f.1, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
      inv := { obj := fun x => (x, PUnit.unit), map := fun f => (f, PUnit.unit),
               map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  rightUnitor_nat := fun _ => rfl
  pentagon := fun _ _ _ _ => rfl
  triangle := fun _ _ => rfl

/-- A diagram of small categories indexed by a small category `K`, i.e., a functor `K → Cat`. -/
structure CatDiagram (K : SmallCat.{u}) where
  obj : K.Obj → SmallCat.{u}
  map : ∀ {k l : K.Obj}, K.Hom k l → SmallFunc (obj k) (obj l)
  map_id : ∀ k : K.Obj, map (K.id k) = SmallFunc.id (obj k)
  map_comp : ∀ {k l m : K.Obj} (u : K.Hom k l) (v : K.Hom l m),
    map (K.comp u v) = SmallFunc.comp (map u) (map v)

/-- A natural transformation between diagrams `F, G : K → Cat`. -/
structure CatDiagramHom {K : SmallCat.{u}} (F G : CatDiagram K) where
  app : ∀ k : K.Obj, SmallFunc (F.obj k) (G.obj k)
  naturality : ∀ {k l : K.Obj} (u : K.Hom k l),
    SmallFunc.comp (F.map u) (app l) = SmallFunc.comp (app k) (G.map u)

/-- A modification `μ : η ⇛ θ` between two natural transformations `η, θ : F ⇒ G`. -/
structure Modification {K : SmallCat.{u}} {F G : CatDiagram K}
    (η θ : CatDiagramHom F G) where
  app : ∀ k : K.Obj, SmallNatTrans (η.app k) (θ.app k)
  naturality : ∀ {k l : K.Obj} (u : K.Hom k l) (x : (F.obj k).Obj),
    HEq ((G.map u).map ((app k).app x)) ((app l).app ((F.map u).obj x))

/-- The Cartesian monoidal category `Fun(K, Cat)` of diagrams `K → Cat`. -/
def funCatMonoidal (K : SmallCat.{u}) : MonoidalCat.{u} where
  Obj := CatDiagram K
  Hom := fun F G => CatDiagramHom F G
  id := fun F =>
    { app := fun k => SmallFunc.id (F.obj k)
      naturality := fun _ => rfl }
  comp := fun {F _ _} η θ =>
    { app := fun k => SmallFunc.comp (η.app k) (θ.app k)
      naturality := fun u => by
        change SmallFunc.comp (SmallFunc.comp (F.map u) (η.app _)) (θ.app _) = _
        rw [η.naturality u]
        change SmallFunc.comp (η.app _) (SmallFunc.comp _ (θ.app _)) = _
        rw [θ.naturality u]
        rfl }
  id_comp := fun _ => by have hext : ∀ {F G : CatDiagram K} {a b : CatDiagramHom F G}, a.app = b.app → a = b := (by intro F G a b h; cases a; cases b; cases h; rfl); exact hext rfl
  comp_id := fun _ => by have hext : ∀ {F G : CatDiagram K} {a b : CatDiagramHom F G}, a.app = b.app → a = b := (by intro F G a b h; cases a; cases b; cases h; rfl); exact hext rfl
  comp_assoc := fun _ _ _ => by have hext : ∀ {F G : CatDiagram K} {a b : CatDiagramHom F G}, a.app = b.app → a = b := (by intro F G a b h; cases a; cases b; cases h; rfl); exact hext rfl
  tensorObj := fun F G =>
    { obj := fun k => prodSmallCat (F.obj k) (G.obj k)
      map := fun u => prodFunc (F.map u) (G.map u)
      map_id := fun k => by rw [F.map_id, G.map_id]; rfl
      map_comp := fun u v => by rw [F.map_comp, G.map_comp]; rfl }
  tensorHom := fun η θ =>
    { app := fun k => prodFunc (η.app k) (θ.app k)
      naturality := fun u => by
        have h1 := η.naturality u
        have h2 := θ.naturality u
        change prodFunc (SmallFunc.comp _ (η.app _)) (SmallFunc.comp _ (θ.app _)) =
          prodFunc (SmallFunc.comp (η.app _) _) (SmallFunc.comp (θ.app _) _)
        rw [h1, h2] }
  tensor_id := fun _ _ => by have hext : ∀ {F G : CatDiagram K} {a b : CatDiagramHom F G}, a.app = b.app → a = b := (by intro F G a b h; cases a; cases b; cases h; rfl); exact hext rfl
  tensor_comp := fun _ _ _ _ => by have hext : ∀ {F G : CatDiagram K} {a b : CatDiagramHom F G}, a.app = b.app → a = b := (by intro F G a b h; cases a; cases b; cases h; rfl); exact hext rfl
  unitObj :=
    { obj := fun _ => unitSmallCat
      map := fun _ => SmallFunc.id unitSmallCat
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  assoc := fun F G H =>
    { hom := { app := fun k => (catMonoidal.assoc (F.obj k) (G.obj k) (H.obj k)).hom
               naturality := fun _ => rfl }
      inv := { app := fun k => (catMonoidal.assoc (F.obj k) (G.obj k) (H.obj k)).inv
               naturality := fun _ => rfl }
      hom_inv_id := by have hext : ∀ {F G : CatDiagram K} {a b : CatDiagramHom F G}, a.app = b.app → a = b := (by intro F G a b h; cases a; cases b; cases h; rfl); exact hext rfl
      inv_hom_id := by have hext : ∀ {F G : CatDiagram K} {a b : CatDiagramHom F G}, a.app = b.app → a = b := (by intro F G a b h; cases a; cases b; cases h; rfl); exact hext rfl }
  assoc_nat := fun _ _ _ => by have hext : ∀ {F G : CatDiagram K} {a b : CatDiagramHom F G}, a.app = b.app → a = b := (by intro F G a b h; cases a; cases b; cases h; rfl); exact hext rfl
  leftUnitor := fun F =>
    { hom := { app := fun k => (catMonoidal.leftUnitor (F.obj k)).hom
               naturality := fun _ => rfl }
      inv := { app := fun k => (catMonoidal.leftUnitor (F.obj k)).inv
               naturality := fun _ => rfl }
      hom_inv_id := by have hext : ∀ {F G : CatDiagram K} {a b : CatDiagramHom F G}, a.app = b.app → a = b := (by intro F G a b h; cases a; cases b; cases h; rfl); exact hext rfl
      inv_hom_id := by have hext : ∀ {F G : CatDiagram K} {a b : CatDiagramHom F G}, a.app = b.app → a = b := (by intro F G a b h; cases a; cases b; cases h; rfl); exact hext rfl }
  leftUnitor_nat := fun _ => by have hext : ∀ {F G : CatDiagram K} {a b : CatDiagramHom F G}, a.app = b.app → a = b := (by intro F G a b h; cases a; cases b; cases h; rfl); exact hext rfl
  rightUnitor := fun F =>
    { hom := { app := fun k => (catMonoidal.rightUnitor (F.obj k)).hom
               naturality := fun _ => rfl }
      inv := { app := fun k => (catMonoidal.rightUnitor (F.obj k)).inv
               naturality := fun _ => rfl }
      hom_inv_id := by have hext : ∀ {F G : CatDiagram K} {a b : CatDiagramHom F G}, a.app = b.app → a = b := (by intro F G a b h; cases a; cases b; cases h; rfl); exact hext rfl
      inv_hom_id := by have hext : ∀ {F G : CatDiagram K} {a b : CatDiagramHom F G}, a.app = b.app → a = b := (by intro F G a b h; cases a; cases b; cases h; rfl); exact hext rfl }
  rightUnitor_nat := fun _ => by have hext : ∀ {F G : CatDiagram K} {a b : CatDiagramHom F G}, a.app = b.app → a = b := (by intro F G a b h; cases a; cases b; cases h; rfl); exact hext rfl
  pentagon := fun _ _ _ _ => by have hext : ∀ {F G : CatDiagram K} {a b : CatDiagramHom F G}, a.app = b.app → a = b := (by intro F G a b h; cases a; cases b; cases h; rfl); exact hext rfl
  triangle := fun _ _ => by have hext : ∀ {F G : CatDiagram K} {a b : CatDiagramHom F G}, a.app = b.app → a = b := (by intro F G a b h; cases a; cases b; cases h; rfl); exact hext rfl

/-- The constant diagram functor `const_K : Cat → Fun(K, Cat)`. -/
def constFunc (K : SmallCat.{u}) : Func catMonoidal.{u}.toCat (funCatMonoidal K).toCat where
  obj := fun C =>
    { obj := fun _ => C
      map := fun _ => SmallFunc.id C
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map := fun F =>
    { app := fun _ => F
      naturality := fun _ => rfl }
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- An object of the limit category `lim_K F`: a compatible family of objects `(x_k)_{k ∈ K}`. -/
structure LimObj {K : SmallCat.{u}} (F : CatDiagram K) where
  val : ∀ k : K.Obj, (F.obj k).Obj
  compat : ∀ {k l : K.Obj} (u : K.Hom k l), (F.map u).obj (val k) = val l

/-- A morphism in the limit category `lim_K F`: a compatible family of morphisms `(f_k)_{k ∈ K}`. -/
structure LimHom {K : SmallCat.{u}} {F : CatDiagram K} (x y : LimObj F) where
  val : ∀ k : K.Obj, (F.obj k).Hom (x.val k) (y.val k)
  compat : ∀ {k l : K.Obj} (u : K.Hom k l), HEq ((F.map u).map (val k)) (val l)


/-- The limit category `lim_K F` of a diagram `F : K → Cat`. -/
def limSmallCat {K : SmallCat.{u}} (F : CatDiagram K) : SmallCat.{u} where
  Obj := LimObj F
  Hom := LimHom
  id := fun x =>
    { val := fun k => (F.obj k).id (x.val k)
      compat := fun {k l} u => by
        rw [(F.map u).map_id]
        have hid : ∀ {C : SmallCat.{u}} {a b : C.Obj}, a = b → HEq (C.id a) (C.id b) := by
          intro C a b h; cases h; exact HEq.rfl
        exact hid (x.compat u) }
  comp := fun {x y z} f g =>
    { val := fun k => (F.obj k).comp (f.val k) (g.val k)
      compat := fun {k l} u => by
        rw [(F.map u).map_comp]
        have hcomp : ∀ {C : SmallCat.{u}} {a₁ a₂ b₁ b₂ c₁ c₂ : C.Obj}
            {f₁ : C.Hom a₁ b₁} {f₂ : C.Hom a₂ b₂} {g₁ : C.Hom b₁ c₁} {g₂ : C.Hom b₂ c₂},
            a₁ = a₂ → b₁ = b₂ → c₁ = c₂ → HEq f₁ f₂ → HEq g₁ g₂ →
            HEq (C.comp f₁ g₁) (C.comp f₂ g₂) := by
          intro C a₁ a₂ b₁ b₂ c₁ c₂ f₁ f₂ g₁ g₂ ha hb hc hf hg
          cases ha; cases hb; cases hc; cases eq_of_heq hf; cases eq_of_heq hg; exact HEq.rfl
        exact hcomp (x.compat u) (y.compat u) (z.compat u) (f.compat u) (g.compat u) }
  id_comp := fun {x y} f => by
    have hext : ∀ {a b : LimHom x y}, a.val = b.val → a = b := by
      intro a b h; cases a; cases b; cases h; rfl
    exact hext (funext fun k => (F.obj k).id_comp (f.val k))
  comp_id := fun {x y} f => by
    have hext : ∀ {a b : LimHom x y}, a.val = b.val → a = b := by
      intro a b h; cases a; cases b; cases h; rfl
    exact hext (funext fun k => (F.obj k).comp_id (f.val k))
  comp_assoc := fun {w x y z} f g h => by
    have hext : ∀ {a b : LimHom w z}, a.val = b.val → a = b := by
      intro a b h'; cases a; cases b; cases h'; rfl
    exact hext (funext fun k => (F.obj k).comp_assoc (f.val k) (g.val k) (h.val k))

/-- Projection functor `lim_K F → F(k)` at an object `k ∈ K`. -/
def limProj {K : SmallCat.{u}} (F : CatDiagram K) (k : K.Obj) :
    SmallFunc (limSmallCat F) (F.obj k) where
  obj := fun x => x.val k
  map := fun f => f.val k
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- The limit functor `lim_K : Fun(K, Cat) → Cat`. -/
def limFunc (K : SmallCat.{u}) : Func (funCatMonoidal K).toCat catMonoidal.{u}.toCat where
  obj := limSmallCat
  map := fun {F G} η =>
    { obj := fun x =>
        { val := fun k => (η.app k).obj (x.val k)
          compat := fun {k l} u => by
            have hnat : (η.app l).obj ((F.map u).obj (x.val k)) =
                (G.map u).obj ((η.app k).obj (x.val k)) :=
              congrArg (fun Φ : SmallFunc (F.obj k) (G.obj l) => Φ.obj (x.val k)) (η.naturality u)
            exact hnat.symm.trans (congrArg (η.app l).obj (x.compat u)) }
      map := fun {x y} f =>
        { val := fun k => (η.app k).map (f.val k)
          compat := fun {k l} u => by
            have h1 : HEq ((G.map u).map ((η.app k).map (f.val k)))
                ((η.app l).map ((F.map u).map (f.val k))) := by
              have hnat := η.naturality u
              change HEq ((SmallFunc.comp (η.app k) (G.map u)).map (f.val k))
                ((SmallFunc.comp (F.map u) (η.app l)).map (f.val k))
              rw [hnat]
            have hmap : ∀ {C D : SmallCat.{u}} (Φ : SmallFunc C D) {a₁ a₂ b₁ b₂ : C.Obj}
                {f₁ : C.Hom a₁ b₁} {f₂ : C.Hom a₂ b₂},
                a₁ = a₂ → b₁ = b₂ → HEq f₁ f₂ → HEq (Φ.map f₁) (Φ.map f₂) := by
              intro C D Φ a₁ a₂ b₁ b₂ f₁ f₂ ha hb hf
              cases ha; cases hb; cases eq_of_heq hf; exact HEq.rfl
            exact h1.trans (hmap (η.app l) (x.compat u) (y.compat u) (f.compat u)) }
      map_id := fun x => by
        have hext : ∀ {u v : LimObj G} {a b : LimHom u v}, a.val = b.val → a = b := by
          intro u v a b h; cases a; cases b; cases h; rfl
        exact hext (funext fun k => (η.app k).map_id (x.val k))
      map_comp := fun {x y z} f g => by
        have hext : ∀ {u v : LimObj G} {a b : LimHom u v}, a.val = b.val → a = b := by
          intro u v a b h; cases a; cases b; cases h; rfl
        exact hext (funext fun k => (η.app k).map_comp (f.val k) (g.val k)) }
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Hom-category of the usual 2-category `Fun(K, Cat)`: natural transformations and
modifications. -/
def natSmallCat {K : SmallCat.{u}} (F G : CatDiagram K) : SmallCat.{u} where
  Obj := CatDiagramHom F G
  Hom := Modification
  id := fun η =>
    { app := fun k =>
        { app := fun x => (G.obj k).id ((η.app k).obj x)
          naturality := fun f => by
            rw [(G.obj k).id_comp, (G.obj k).comp_id] }
      naturality := fun {k l} u x => by
        rw [(G.map u).map_id]
        have hid : ∀ {C : SmallCat.{u}} {a b : C.Obj}, a = b → HEq (C.id a) (C.id b) := by
          intro C a b h; cases h; exact HEq.rfl
        exact hid (congrArg (fun Φ : SmallFunc (F.obj k) (G.obj l) => Φ.obj x) (η.naturality u).symm) }
  comp := fun {η θ ξ} μ ν =>
    { app := fun k =>
        { app := fun x => (G.obj k).comp ((μ.app k).app x) ((ν.app k).app x)
          naturality := fun f => by
            rw [← (G.obj k).comp_assoc, (μ.app k).naturality f,
              (G.obj k).comp_assoc, (ν.app k).naturality f, ← (G.obj k).comp_assoc] }
      naturality := fun {k l} u x => by
        rw [(G.map u).map_comp]
        have hcomp : ∀ {C : SmallCat.{u}} {a₁ a₂ b₁ b₂ c₁ c₂ : C.Obj}
            {f₁ : C.Hom a₁ b₁} {f₂ : C.Hom a₂ b₂} {g₁ : C.Hom b₁ c₁} {g₂ : C.Hom b₂ c₂},
            a₁ = a₂ → b₁ = b₂ → c₁ = c₂ → HEq f₁ f₂ → HEq g₁ g₂ →
            HEq (C.comp f₁ g₁) (C.comp f₂ g₂) := by
          intro C a₁ a₂ b₁ b₂ c₁ c₂ f₁ f₂ g₁ g₂ ha hb hc hf hg
          cases ha; cases hb; cases hc; cases eq_of_heq hf; cases eq_of_heq hg; exact HEq.rfl
        exact hcomp
          (congrArg (fun Φ : SmallFunc (F.obj k) (G.obj l) => Φ.obj x) (η.naturality u).symm)
          (congrArg (fun Φ : SmallFunc (F.obj k) (G.obj l) => Φ.obj x) (θ.naturality u).symm)
          (congrArg (fun Φ : SmallFunc (F.obj k) (G.obj l) => Φ.obj x) (ξ.naturality u).symm)
          (μ.naturality u x) (ν.naturality u x) }
  id_comp := fun {η θ} μ => by
    have hext : ∀ {a b : Modification η θ}, (∀ k x, (a.app k).app x = (b.app k).app x) → a = b := by
      intro a b h
      cases a with | mk aa _ =>
      cases b with | mk ba _ =>
      have hnt : ∀ {C D : SmallCat.{u}} {Φ Ψ : SmallFunc C D} {s t : SmallNatTrans Φ Ψ},
          (∀ x, s.app x = t.app x) → s = t := by
        intro C D Φ Ψ s t hst; cases s; cases t; have h' : _ = _ := funext hst; cases h'; rfl
      have ha : aa = ba := funext fun k => hnt (h k)
      cases ha; rfl
    exact hext fun k x => (G.obj k).id_comp ((μ.app k).app x)
  comp_id := fun {η θ} μ => by
    have hext : ∀ {a b : Modification η θ}, (∀ k x, (a.app k).app x = (b.app k).app x) → a = b := by
      intro a b h
      cases a with | mk aa _ =>
      cases b with | mk ba _ =>
      have hnt : ∀ {C D : SmallCat.{u}} {Φ Ψ : SmallFunc C D} {s t : SmallNatTrans Φ Ψ},
          (∀ x, s.app x = t.app x) → s = t := by
        intro C D Φ Ψ s t hst; cases s; cases t; have h' : _ = _ := funext hst; cases h'; rfl
      have ha : aa = ba := funext fun k => hnt (h k)
      cases ha; rfl
    exact hext fun k x => (G.obj k).comp_id ((μ.app k).app x)
  comp_assoc := fun {η θ ξ ζ} μ ν ρ => by
    have hext : ∀ {a b : Modification η ζ}, (∀ k x, (a.app k).app x = (b.app k).app x) → a = b := by
      intro a b h
      cases a with | mk aa _ =>
      cases b with | mk ba _ =>
      have hnt : ∀ {C D : SmallCat.{u}} {Φ Ψ : SmallFunc C D} {s t : SmallNatTrans Φ Ψ},
          (∀ x, s.app x = t.app x) → s = t := by
        intro C D Φ Ψ s t hst; cases s; cases t; have h' : _ = _ := funext hst; cases h'; rfl
      have ha : aa = ba := funext fun k => hnt (h k)
      cases ha; rfl
    exact hext fun k x => (G.obj k).comp_assoc ((μ.app k).app x) ((ν.app k).app x) ((ρ.app k).app x)

/-- The usual 2-category (`Cat`-enriched category) structure on `Fun(K, Cat)`. -/
def usualFun2Cat (K : SmallCat.{u}) :
    EnrichedStructure catMonoidal.{u} (CatDiagram K) natSmallCat where
  id := fun F =>
    { obj := fun _ => (funCatMonoidal K).id F
      map := fun _ => (natSmallCat F F).id ((funCatMonoidal K).id F)
      map_id := fun _ => rfl
      map_comp := fun _ _ => by
        have hext : ∀ {a b : Modification ((funCatMonoidal K).id F) ((funCatMonoidal K).id F)},
            (∀ k x, (a.app k).app x = (b.app k).app x) → a = b := by
          intro a b h
          cases a with | mk aa _ =>
          cases b with | mk ba _ =>
          have hnt : ∀ {C D : SmallCat.{u}} {Φ Ψ : SmallFunc C D} {s t : SmallNatTrans Φ Ψ},
              (∀ x, s.app x = t.app x) → s = t := by
            intro C D Φ Ψ s t hst; cases s; cases t; have h' : _ = _ := funext hst; cases h'; rfl
          have ha : aa = ba := funext fun k => hnt (h k)
          cases ha; rfl
        exact hext fun k x => ((F.obj k).id_comp ((F.obj k).id x)).symm }
  comp := fun F G H =>
    { obj := fun p => (funCatMonoidal K).comp p.2 p.1
      map := fun {p q} m =>
        { app := fun k =>
            { app := fun x =>
                (H.obj k).comp ((p.1.app k).map ((m.2.app k).app x))
                  ((m.1.app k).app ((q.2.app k).obj x))
              naturality := fun {x y} f => by
                dsimp only [funCatMonoidal, SmallFunc.comp]
                rw [← (H.obj k).comp_assoc, ← (p.1.app k).map_comp,
                  (m.2.app k).naturality f, (p.1.app k).map_comp,
                  (H.obj k).comp_assoc, (m.1.app k).naturality, ← (H.obj k).comp_assoc] }
          naturality := fun {k l} u x => by
            change HEq ((H.map u).map ((H.obj k).comp ((p.1.app k).map ((m.2.app k).app x))
              ((m.1.app k).app ((q.2.app k).obj x)))) _
            rw [(H.map u).map_comp]
            have hmap : ∀ {C D : SmallCat.{u}} (Φ : SmallFunc C D) {a₁ a₂ b₁ b₂ : C.Obj}
                {f₁ : C.Hom a₁ b₁} {f₂ : C.Hom a₂ b₂},
                a₁ = a₂ → b₁ = b₂ → HEq f₁ f₂ → HEq (Φ.map f₁) (Φ.map f₂) := by
              intro C D Φ a₁ a₂ b₁ b₂ f₁ f₂ ha hb hf
              cases ha; cases hb; cases eq_of_heq hf; exact HEq.rfl
            have hcomp : ∀ {C : SmallCat.{u}} {a₁ a₂ b₁ b₂ c₁ c₂ : C.Obj}
                {f₁ : C.Hom a₁ b₁} {f₂ : C.Hom a₂ b₂} {g₁ : C.Hom b₁ c₁} {g₂ : C.Hom b₂ c₂},
                a₁ = a₂ → b₁ = b₂ → c₁ = c₂ → HEq f₁ f₂ → HEq g₁ g₂ →
                HEq (C.comp f₁ g₁) (C.comp f₂ g₂) := by
              intro C a₁ a₂ b₁ b₂ c₁ c₂ f₁ f₂ g₁ g₂ ha hb hc hf hg
              cases ha; cases hb; cases hc; cases eq_of_heq hf; cases eq_of_heq hg; exact HEq.rfl
            have h1 : HEq ((H.map u).map ((p.1.app k).map ((m.2.app k).app x)))
                ((p.1.app l).map ((m.2.app l).app ((F.map u).obj x))) := by
              have hnat : HEq ((H.map u).map ((p.1.app k).map ((m.2.app k).app x)))
                  ((p.1.app l).map ((G.map u).map ((m.2.app k).app x))) := by
                have hp := p.1.naturality u
                change HEq ((SmallFunc.comp (p.1.app k) (H.map u)).map ((m.2.app k).app x))
                  ((SmallFunc.comp (G.map u) (p.1.app l)).map ((m.2.app k).app x))
                rw [hp]
              exact hnat.trans (hmap (p.1.app l)
                (congrArg (fun Φ : SmallFunc (F.obj k) (G.obj l) => Φ.obj x) (p.2.naturality u).symm)
                (congrArg (fun Φ : SmallFunc (F.obj k) (G.obj l) => Φ.obj x) (q.2.naturality u).symm)
                (m.2.naturality u x))
            have h2 : HEq ((H.map u).map ((m.1.app k).app ((q.2.app k).obj x)))
                ((m.1.app l).app ((q.2.app l).obj ((F.map u).obj x))) := by
              have happ : ∀ {C D : SmallCat.{u}} {Φ Ψ : SmallFunc C D} (τ : SmallNatTrans Φ Ψ)
                  {a b : C.Obj}, a = b → HEq (τ.app a) (τ.app b) := by
                intro C D Φ Ψ τ a b h; cases h; exact HEq.rfl
              exact (m.1.naturality u ((q.2.app k).obj x)).trans
                (happ (m.1.app l) (congrArg (fun Φ : SmallFunc (F.obj k) (G.obj l) => Φ.obj x) (q.2.naturality u).symm))
            have ha : (H.map u).obj ((p.1.app k).obj ((p.2.app k).obj x)) =
                (p.1.app l).obj ((p.2.app l).obj ((F.map u).obj x)) :=
              (congrArg (fun Φ : SmallFunc (G.obj k) (H.obj l) => Φ.obj ((p.2.app k).obj x)) (p.1.naturality u).symm).trans
                (congrArg (p.1.app l).obj (congrArg (fun Φ : SmallFunc (F.obj k) (G.obj l) => Φ.obj x) (p.2.naturality u).symm))
            have hb : (H.map u).obj ((p.1.app k).obj ((q.2.app k).obj x)) =
                (p.1.app l).obj ((q.2.app l).obj ((F.map u).obj x)) :=
              (congrArg (fun Φ : SmallFunc (G.obj k) (H.obj l) => Φ.obj ((q.2.app k).obj x)) (p.1.naturality u).symm).trans
                (congrArg (p.1.app l).obj (congrArg (fun Φ : SmallFunc (F.obj k) (G.obj l) => Φ.obj x) (q.2.naturality u).symm))
            have hc : (H.map u).obj ((q.1.app k).obj ((q.2.app k).obj x)) =
                (q.1.app l).obj ((q.2.app l).obj ((F.map u).obj x)) :=
              (congrArg (fun Φ : SmallFunc (G.obj k) (H.obj l) => Φ.obj ((q.2.app k).obj x)) (q.1.naturality u).symm).trans
                (congrArg (q.1.app l).obj (congrArg (fun Φ : SmallFunc (F.obj k) (G.obj l) => Φ.obj x) (q.2.naturality u).symm))
            exact hcomp ha hb hc h1 h2 }
      map_id := fun p => by
        have hext : ∀ {a b : Modification ((funCatMonoidal K).comp p.2 p.1) ((funCatMonoidal K).comp p.2 p.1)},
            (∀ k x, (a.app k).app x = (b.app k).app x) → a = b := by
          intro a b h
          cases a with | mk aa _ =>
          cases b with | mk ba _ =>
          have hnt : ∀ {C D : SmallCat.{u}} {Φ Ψ : SmallFunc C D} {s t : SmallNatTrans Φ Ψ},
              (∀ x, s.app x = t.app x) → s = t := by
            intro C D Φ Ψ s t hst; cases s; cases t; have h' : _ = _ := funext hst; cases h'; rfl
          have ha : aa = ba := funext fun k => hnt (h k)
          cases ha; rfl
        exact hext fun k x => by
          dsimp only [catMonoidal, prodSmallCat, natSmallCat, funCatMonoidal, SmallFunc.comp]
          rw [(p.1.app k).map_id, (H.obj k).id_comp]
      map_comp := fun {p q r} m n => by
        have hext : ∀ {a b : Modification ((funCatMonoidal K).comp p.2 p.1) ((funCatMonoidal K).comp r.2 r.1)},
            (∀ k x, (a.app k).app x = (b.app k).app x) → a = b := by
          intro a b h
          cases a with | mk aa _ =>
          cases b with | mk ba _ =>
          have hnt : ∀ {C D : SmallCat.{u}} {Φ Ψ : SmallFunc C D} {s t : SmallNatTrans Φ Ψ},
              (∀ x, s.app x = t.app x) → s = t := by
            intro C D Φ Ψ s t hst; cases s; cases t; have h' : _ = _ := funext hst; cases h'; rfl
          have ha : aa = ba := funext fun k => hnt (h k)
          cases ha; rfl
        exact hext fun k x => by
          dsimp only [catMonoidal, prodSmallCat, natSmallCat, funCatMonoidal, SmallFunc.comp]
          rw [(p.1.app k).map_comp, (H.obj k).comp_assoc,
            ← (H.obj k).comp_assoc ((p.1.app k).map ((n.2.app k).app x)),
            (m.1.app k).naturality ((n.2.app k).app x),
            (H.obj k).comp_assoc, ← (H.obj k).comp_assoc] }
  comp_assoc := fun F G H I => by
    have hfext : ∀ {C D : SmallCat.{u}} {Φ Ψ : SmallFunc C D},
        Φ.obj = Ψ.obj → (∀ {X Y} (f : C.Hom X Y), HEq (Φ.map f) (Ψ.map f)) → Φ = Ψ := by
      intro C D Φ Ψ hobj hmap
      cases Φ with | mk fo fm _ _ =>
      cases Ψ with | mk go gm _ _ =>
      cases hobj
      have hm : @fm = @gm := funext fun X => funext fun Y => funext fun f => eq_of_heq (hmap f)
      cases hm; rfl
    refine hfext rfl fun {p q} m => heq_of_eq ?_
    have hext : ∀ {η θ : CatDiagramHom F I} {a b : Modification η θ},
        (∀ k x, (a.app k).app x = (b.app k).app x) → a = b := by
      intro η θ a b h
      cases a with | mk aa _ =>
      cases b with | mk ba _ =>
      have hnt : ∀ {C D : SmallCat.{u}} {Φ Ψ : SmallFunc C D} {s t : SmallNatTrans Φ Ψ},
          (∀ x, s.app x = t.app x) → s = t := by
        intro C D Φ Ψ s t hst; cases s; cases t; have h' : _ = _ := funext hst; cases h'; rfl
      have ha : aa = ba := funext fun k => hnt (h k)
      cases ha; rfl
    exact hext fun k x => by
      dsimp only [catMonoidal, prodFunc, prodSmallCat, funCatMonoidal, SmallFunc.comp, SmallFunc.id]
      rw [(p.1.1.app k).map_comp, (I.obj k).comp_assoc]
  left_unit := fun F G => by
    have hfext : ∀ {C D : SmallCat.{u}} {Φ Ψ : SmallFunc C D},
        Φ.obj = Ψ.obj → (∀ {X Y} (f : C.Hom X Y), HEq (Φ.map f) (Ψ.map f)) → Φ = Ψ := by
      intro C D Φ Ψ hobj hmap
      cases Φ with | mk fo fm _ _ =>
      cases Ψ with | mk go gm _ _ =>
      cases hobj
      have hm : @fm = @gm := funext fun X => funext fun Y => funext fun f => eq_of_heq (hmap f)
      cases hm; rfl
    refine hfext rfl fun {p q} m => heq_of_eq ?_
    have hext : ∀ {η θ : CatDiagramHom F G} {a b : Modification η θ},
        (∀ k x, (a.app k).app x = (b.app k).app x) → a = b := by
      intro η θ a b h
      cases a with | mk aa _ =>
      cases b with | mk ba _ =>
      have hnt : ∀ {C D : SmallCat.{u}} {Φ Ψ : SmallFunc C D} {s t : SmallNatTrans Φ Ψ},
          (∀ x, s.app x = t.app x) → s = t := by
        intro C D Φ Ψ s t hst; cases s; cases t; have h' : _ = _ := funext hst; cases h'; rfl
      have ha : aa = ba := funext fun k => hnt (h k)
      cases ha; rfl
    exact hext fun k x => by
      dsimp only [catMonoidal, prodFunc, prodSmallCat, funCatMonoidal, natSmallCat, SmallFunc.comp, SmallFunc.id]
      exact (G.obj k).comp_id _
  right_unit := fun F G => by
    have hfext : ∀ {C D : SmallCat.{u}} {Φ Ψ : SmallFunc C D},
        Φ.obj = Ψ.obj → (∀ {X Y} (f : C.Hom X Y), HEq (Φ.map f) (Ψ.map f)) → Φ = Ψ := by
      intro C D Φ Ψ hobj hmap
      cases Φ with | mk fo fm _ _ =>
      cases Ψ with | mk go gm _ _ =>
      cases hobj
      have hm : @fm = @gm := funext fun X => funext fun Y => funext fun f => eq_of_heq (hmap f)
      cases hm; rfl
    refine hfext rfl fun {p q} m => heq_of_eq ?_
    have hext : ∀ {η θ : CatDiagramHom F G} {a b : Modification η θ},
        (∀ k x, (a.app k).app x = (b.app k).app x) → a = b := by
      intro η θ a b h
      cases a with | mk aa _ =>
      cases b with | mk ba _ =>
      have hnt : ∀ {C D : SmallCat.{u}} {Φ Ψ : SmallFunc C D} {s t : SmallNatTrans Φ Ψ},
          (∀ x, s.app x = t.app x) → s = t := by
        intro C D Φ Ψ s t hst; cases s; cases t; have h' : _ = _ := funext hst; cases h'; rfl
      have ha : aa = ba := funext fun k => hnt (h k)
      cases ha; rfl
    exact hext fun k x => by
      dsimp only [catMonoidal, prodFunc, prodSmallCat, funCatMonoidal, natSmallCat, SmallFunc.comp, SmallFunc.id]
      rw [(p.1.app k).map_id, (G.obj k).id_comp]

/-- The walking arrow category `Δ¹` (`false → true`). -/
def delta1 : SmallCat.{u} where
  Obj := ULift.{u} Bool
  Hom := fun a b => ULift.{u} (PLift (a.down = false ∨ b.down = true))
  id := fun a =>
    match a with
    | ULift.up false => ULift.up (PLift.up (Or.inl rfl))
    | ULift.up true => ULift.up (PLift.up (Or.inr rfl))
  comp := fun {a b c} f g =>
    ULift.up (PLift.up (match a, b, c, f.down.down, g.down.down with
      | ULift.up false, _, _, _, _ => Or.inl rfl
      | ULift.up true, _, ULift.up true, _, _ => Or.inr rfl
      | ULift.up true, ULift.up false, _, Or.inl h, _ => False.elim (Bool.noConfusion h)
      | ULift.up true, ULift.up false, _, Or.inr h, _ => False.elim (Bool.noConfusion h)
      | ULift.up true, ULift.up true, ULift.up false, _, Or.inl h => False.elim (Bool.noConfusion h)
      | ULift.up true, ULift.up true, ULift.up false, _, Or.inr h => False.elim (Bool.noConfusion h)))
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- Evaluation at the initial vertex `0 = false` of `Δ¹`, denoted `d₁ : Fun(Δ¹, Cat) → Cat`. -/
def d1Func : Func (funCatMonoidal delta1.{u}).toCat catMonoidal.{u}.toCat where
  obj := fun F => F.obj (ULift.up false)
  map := fun η => η.app (ULift.up false)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/--
Main theorem (MathOverflow 504502):

1. **General equivalence of enriched structures (`τ_β W_self ≅ W_α`)**: For any monoidal
   category `V`, closed monoidal category `(W, C)`, strong monoidal functor `α : V → W`, and
   adjunction `α ⊣ β`, there exist the canonical doctrinal lax monoidal structure `L` on `β`,
   the canonical self-enrichment `W_self` of `W`, the transferred enrichment `τ_L W_self`,
   and the `V`-linear tensored enrichment `W_α`, together with an isomorphism of `V`-enriched
   categories `τ_L W_self ≅ W_α` that is the identity on objects and hom-objects.
2. **Functor 2-categories (`τ_{lim_K} Fun(K, Cat)_self ≅ Fun(K, Cat)`)**: For every small
   category `K`, `Fun(K, Cat)` admits a Cartesian closed structure `CK`, `const_K` extends
   to a strong monoidal functor left adjoint to `lim_K`, and the transferred enrichment
   `τ_{lim_K} (Fun(K, Cat)_self)` is isomorphic as a `Cat`-enriched category to
   `usualFun2Cat K` via the canonical evaluation isomorphism (identity on objects).
3. **Walking arrow specialization (`τ_{d₁} Fun(Δ¹, Cat)_self ≅ Fun(Δ¹, Cat)`)**: For
   `K = Δ¹`, `const_{Δ¹}` is left adjoint to `d₁` (evaluation at `0`), and the transferred
   enrichment `τ_{d₁} (Fun(Δ¹, Cat)_self)` is isomorphic as a `Cat`-enriched category to
   `usualFun2Cat Δ¹` via the canonical evaluation isomorphism (identity on objects).
-/
theorem main :
    -- Part 1: General equivalence τ_β (W_self) ≅ W_α
    (∀ (V W : MonoidalCat.{u}) (C : ClosedStructure W)
      (α : Func V.toCat W.toCat) (sα : StrongMonoidalStructure V W α)
      (β : Func W.toCat V.toCat) (adj : Adjunction α β),
      ∃ (L : LaxMonoidalStructure W V β)
        (Wself : EnrichedStructure W W.Obj C.ihom)
        (Tβ : EnrichedStructure V W.Obj (fun X Y => β.obj (C.ihom X Y)))
        (Wα : EnrichedStructure V W.Obj (fun X Y => β.obj (C.ihom X Y)))
        (e : EnrichedIso Tβ Wα),
        IsDoctrinalLaxMonoidal sα adj L ∧
        IsCanonicalSelfEnrichment C Wself ∧
        IsTransferEnrichment L Wself Tβ ∧
        IsLinearEnrichment C sα adj Wα ∧
        e.objEquiv = Bijection.refl W.Obj ∧
        (∀ X Y : W.Obj, HEq (e.homIso X Y) (Iso.refl V.toCat (β.obj (C.ihom X Y))))) ∧
    -- Part 2: Intended application for general K: τ_{lim_K} (Fun(K, Cat)_self) ≅ usualFun2Cat K
    (∀ (K : SmallCat.{u}),
      ∃ (CK : ClosedStructure (funCatMonoidal K))
        (sConst : StrongMonoidalStructure catMonoidal.{u} (funCatMonoidal K) (constFunc K))
        (adjK : Adjunction (constFunc K) (limFunc K))
        (LK : LaxMonoidalStructure (funCatMonoidal K) catMonoidal.{u} (limFunc K))
        (WselfK : EnrichedStructure (funCatMonoidal K) (CatDiagram K) CK.ihom)
        (Tlim : EnrichedStructure catMonoidal.{u} (CatDiagram K)
          (fun F G => (limFunc K).obj (CK.ihom F G)))
        (eK : EnrichedIso Tlim (usualFun2Cat K)),
        (∀ (C : SmallCat.{u}) (x : C.Obj) (k : K.Obj), ((adjK.unit C).obj x).val k = x) ∧
        (∀ (F : CatDiagram K) (k : K.Obj), (adjK.counit F).app k = limProj F k) ∧
        IsDoctrinalLaxMonoidal sConst adjK LK ∧
        IsCanonicalSelfEnrichment CK WselfK ∧
        IsTransferEnrichment LK WselfK Tlim ∧
        eK.objEquiv = Bijection.refl (CatDiagram K) ∧
        (∀ (F G : CatDiagram K) (c : ((limFunc K).obj (CK.ihom F G)).Obj),
          HEq (((eK.homIso F G).hom).obj c)
            ((funCatMonoidal K).comp ((funCatMonoidal K).leftUnitor F).inv
              ((funCatMonoidal K).comp
                ((funCatMonoidal K).tensorHom ((constFunc K).map (pointFunc c))
                  ((funCatMonoidal K).id F))
                (linearEv CK adjK F G))))) ∧
    -- Part 3: Main application for K = Δ¹: τ_{d₁} (Fun(Δ¹, Cat)_self) ≅ usualFun2Cat Δ¹
    (∃ (CD : ClosedStructure (funCatMonoidal delta1.{u}))
      (sConst : StrongMonoidalStructure catMonoidal.{u} (funCatMonoidal delta1.{u}) (constFunc delta1.{u}))
      (adjD : Adjunction (constFunc delta1.{u}) d1Func.{u})
      (LD : LaxMonoidalStructure (funCatMonoidal delta1.{u}) catMonoidal.{u} d1Func.{u})
      (WselfD : EnrichedStructure (funCatMonoidal delta1.{u}) (CatDiagram delta1.{u}) CD.ihom)
      (Td1 : EnrichedStructure catMonoidal.{u} (CatDiagram delta1.{u})
        (fun F G => d1Func.obj (CD.ihom F G)))
      (eD : EnrichedIso Td1 (usualFun2Cat delta1.{u})),
      (∀ (C : SmallCat.{u}), adjD.unit C = SmallFunc.id C) ∧
      (∀ (F : CatDiagram delta1.{u}), (adjD.counit F).app (ULift.up false) = SmallFunc.id (F.obj (ULift.up false))) ∧
      IsDoctrinalLaxMonoidal sConst adjD LD ∧
      IsCanonicalSelfEnrichment CD WselfD ∧
      IsTransferEnrichment LD WselfD Td1 ∧
      eD.objEquiv = Bijection.refl (CatDiagram delta1.{u}) ∧
      (∀ (F G : CatDiagram delta1.{u}) (c : (d1Func.obj (CD.ihom F G)).Obj),
        HEq (((eD.homIso F G).hom).obj c)
          ((funCatMonoidal delta1.{u}).comp ((funCatMonoidal delta1.{u}).leftUnitor F).inv
            ((funCatMonoidal delta1.{u}).comp
              ((funCatMonoidal delta1.{u}).tensorHom ((constFunc delta1.{u}).map (pointFunc c))
                ((funCatMonoidal delta1.{u}).id F))
              (linearEv CD adjD F G))))) := by
  sorry

end OMA.S_mo_504502
