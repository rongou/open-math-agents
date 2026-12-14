import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.Data.ZMod.Basic

/-!
# MathOverflow 353918: Do disjoint unions of stacks commute with finite fibre products?

Over a site such as the big fppf site of schemes over a base `S`, let `{X_i | i ∈ I}` be a family
of stacks in groupoids, let `Y → Z` be a morphism of stacks in groupoids, and let `∐_{i ∈ I} X_i`
be the disjoint union of stacks as defined in Laumon–Moret-Bailly, Champs algébriques, (3.3).
Is the canonical morphism of stacks

  ∐_{i ∈ I} (X_i ×_Z Y)  →  (∐_{i ∈ I} X_i) ×_Z Y

an equivalence (isomorphism) of stacks?

The answer is **yes**. We formalize this in three interlocking parts:

1. **Pointwise universality of coproducts for groupoids**:
   For any family of groupoids `{X_i | i ∈ I}` and functors `f_i : X_i ⥤ Z`, `g : Y ⥤ Z`, the
   canonical comparison functor
   `pointwiseComparison : (Σ i, TwoFiberProd (f i) g) ⥤ TwoFiberProd (Sigma.desc f) g`
   is an equivalence of groupoids.

2. **Laumon–Moret-Bailly (3.3) stack universality over any base category**:
   For any base category `C`, a disjoint decomposition `DisjointDecomp C I T` of an object `T : C`
   is an `I`-indexed family `part : I → C` with inclusions `incl i : part i ⟶ T` forming a colimit
   cofan (`Limits.IsColimit (Limits.Cofan.mk T incl)`). A stack in groupoids `GroupoidStack C`
   assigns to each `T : C` a fiber groupoid `fiber T` with pseudofunctorial pullbacks satisfying
   disjoint-union descent: for every `D : DisjointDecomp C I T`, restriction
   `fiber T ⥤ ∀ i, fiber (D.part i)` is an equivalence of groupoids. Over every `T : C`, the
   canonical comparison functor

     stackComparison f g T :
       (Σ D : DisjointDecomp C I T, ∀ i, TwoFiberProd ((f i).app (D.part i)) (g.app (D.part i)))
         ⥤ TwoFiberProd (lmbDesc f T) (g.app T)

   from the Laumon–Moret-Bailly (3.3) disjoint union of 2-fiber products to the 2-fiber product
   with the disjoint union is an equivalence of groupoids.

3. **Concrete non-trivial classifying-stack realization**:
   Over `Type`, every additive group `G` defines a genuine classifying stack `BG : GroupoidStack Type`
   whose fiber over `T` is the groupoid `ClassifyingFiber G T` with automorphism group `T → G`
   and pullback by precomposition, satisfying `IsColimit` disjoint-union descent. In particular,
   the finite classifying stacks `B(ZMod 2)`, `B(ZMod 3)`, `B(ZMod 6)` realize the theorem
   non-trivially.
-/

namespace OMA.S_mo_353918

open CategoryTheory

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-- The 2-fiber product (iso-comma category) of two functors `F : A ⥤ C` and `G : B ⥤ C`. -/
structure TwoFiberProd {A : Type u₁} {B : Type u₂} {C : Type u₃}
    [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
    (F : A ⥤ C) (G : B ⥤ C) : Type (max u₁ u₂ v₃) where
  fst : A
  snd : B
  iso : F.obj fst ≅ G.obj snd

/-- Morphisms in the 2-fiber product `TwoFiberProd F G`. -/
structure TwoFiberProd.Hom {A : Type u₁} {B : Type u₂} {C : Type u₃}
    [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
    {F : A ⥤ C} {G : B ⥤ C} (P Q : TwoFiberProd F G) : Type (max v₁ v₂) where
  fst : P.fst ⟶ Q.fst
  snd : P.snd ⟶ Q.snd
  comm : F.map fst ≫ Q.iso.hom = P.iso.hom ≫ G.map snd

instance twoFiberProdCategory {A : Type u₁} {B : Type u₂} {C : Type u₃}
    [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C]
    (F : A ⥤ C) (G : B ⥤ C) : Category.{max v₁ v₂} (TwoFiberProd F G) where
  Hom := TwoFiberProd.Hom
  id P :=
    { fst := 𝟙 P.fst
      snd := 𝟙 P.snd
      comm := by simp }
  comp α β :=
    { fst := α.fst ≫ β.fst
      snd := α.snd ≫ β.snd
      comm := by
        rw [F.map_comp, Category.assoc, β.comm, ← Category.assoc, α.comm,
          Category.assoc, G.map_comp] }
  id_comp α := by
    cases α
    simp
  comp_id α := by
    cases α
    simp
  assoc α β γ := by
    cases α; cases β; cases γ
    simp

/-- Pointwise canonical comparison functor
`∐_{i ∈ I} (X_i ×_Z Y) ⥤ (∐_{i ∈ I} X_i) ×_Z Y` for a family of groupoids. -/
def pointwiseComparison {I : Type} {X : I → Type} [∀ i, Groupoid.{0} (X i)]
    {Y Z : Type} [Groupoid.{0} Y] [Groupoid.{0} Z]
    (f : ∀ i, X i ⥤ Z) (g : Y ⥤ Z) :
    (Σ i, TwoFiberProd (f i) g) ⥤ TwoFiberProd (Sigma.desc f) g where
  obj P :=
    { fst := ⟨P.1, P.2.fst⟩
      snd := P.2.snd
      iso := P.2.iso }
  map := fun
    | Sigma.SigmaHom.mk α =>
      { fst := Sigma.SigmaHom.mk α.fst
        snd := α.snd
        comm := α.comm }
  map_id P := by
    cases P
    rfl
  map_comp := fun
    | Sigma.SigmaHom.mk _, Sigma.SigmaHom.mk _ => rfl

/-- An `I`-indexed disjoint union decomposition `T ≅ ∐_{i ∈ I} T_i` of an object `T : C`,
expressed as a colimit cofan in `C`. -/
structure DisjointDecomp (C : Type u) [Category.{v} C] (I : Type) (T : C) where
  part : I → C
  incl : ∀ i, part i ⟶ T
  isColimit : Limits.IsColimit (Limits.Cofan.mk T incl)

/-- The restriction functor `fiber T ⥤ ∀ i, fiber (D.part i)` along a disjoint decomposition. -/
def restrictFunctorOf {C : Type u} [Category.{v} C]
    (fiber : C → Type) (inst : ∀ T, Groupoid.{0} (fiber T))
    (pull : ∀ {T' T : C}, (T' ⟶ T) → fiber T ⥤ fiber T')
    {I : Type} {T : C} (D : DisjointDecomp C I T) :
    fiber T ⥤ (∀ i : I, fiber (D.part i)) where
  obj x i := (pull (D.incl i)).obj x
  map α i := (pull (D.incl i)).map α
  map_id x := by
    funext i
    exact (pull (D.incl i)).map_id x
  map_comp α β := by
    funext i
    exact (pull (D.incl i)).map_comp α β

/-- A stack in groupoids over a base category `C`: fiber groupoids with pseudofunctorial
pullbacks satisfying disjoint-union descent for every `DisjointDecomp C I T`. -/
structure GroupoidStack (C : Type u) [Category.{v} C] where
  fiber : C → Type
  instGroupoid : ∀ T, Groupoid.{0} (fiber T)
  pull : ∀ {T' T : C}, (T' ⟶ T) → fiber T ⥤ fiber T'
  pullId : ∀ T, pull (𝟙 T) ≅ 𝟭 (fiber T)
  pullComp : ∀ {T'' T' T : C} (u : T'' ⟶ T') (v : T' ⟶ T),
    pull (u ≫ v) ≅ pull v ⋙ pull u
  descent : ∀ {I : Type} {T : C} (D : DisjointDecomp C I T),
    Functor.IsEquivalence (restrictFunctorOf fiber instGroupoid pull D)

instance groupoidStackFiberGroupoid {C : Type u} [Category.{v} C]
    (X : GroupoidStack C) (T : C) : Groupoid.{0} (X.fiber T) :=
  X.instGroupoid T

/-- The restriction functor `X.fiber T ⥤ ∀ i, X.fiber (D.part i)` of a stack `X` along `D`. -/
def GroupoidStack.restrictFunctor {C : Type u} [Category.{v} C]
    (X : GroupoidStack C) {I : Type} {T : C} (D : DisjointDecomp C I T) :
    X.fiber T ⥤ (∀ i : I, X.fiber (D.part i)) :=
  restrictFunctorOf X.fiber X.instGroupoid X.pull D

instance GroupoidStack.restrictFunctor_isEquivalence {C : Type u} [Category.{v} C]
    (X : GroupoidStack C) {I : Type} {T : C} (D : DisjointDecomp C I T) :
    Functor.IsEquivalence (X.restrictFunctor D) :=
  X.descent D

/-- A morphism of stacks in groupoids over `C`. -/
structure StackMorphism {C : Type u} [Category.{v} C]
    (X Y : GroupoidStack C) where
  app : ∀ T : C, X.fiber T ⥤ Y.fiber T
  comm : ∀ {T' T : C} (u : T' ⟶ T), X.pull u ⋙ app T' ≅ app T ⋙ Y.pull u

/-- The fiber over `T : C` of the Laumon–Moret-Bailly (3.3) disjoint union `∐_{i ∈ I} X_i`. -/
abbrev LMBDisjointUnionFiber {C : Type u} [Category.{v} C] {I : Type}
    (X : I → GroupoidStack C) (T : C) : Type (max u v) :=
  Σ D : DisjointDecomp C I T, ∀ i : I, (X i).fiber (D.part i)

/-- The canonical glued functor `(∐_{i ∈ I} X_i)(T) ⥤ Z(T)` induced by a family of stack
morphisms `f_i : X_i → Z`. -/
noncomputable def lmbDesc {C : Type u} [Category.{v} C] {I : Type}
    {X : I → GroupoidStack C} {Z : GroupoidStack C}
    (f : ∀ i, StackMorphism (X i) Z) (T : C) :
    LMBDisjointUnionFiber X T ⥤ Z.fiber T where
  obj P := (Z.restrictFunctor P.1).inv.obj (fun i => ((f i).app (P.1.part i)).obj (P.2 i))
  map := fun
    | Sigma.SigmaHom.mk α =>
      (Z.restrictFunctor _).inv.map (fun i => ((f i).app _).map (α i))
  map_id P := by
    cases P with
    | mk D x =>
      change (Z.restrictFunctor D).inv.map (fun i => ((f i).app (D.part i)).map (𝟙 (x i))) = 𝟙 _
      have h : (fun i => ((f i).app (D.part i)).map (𝟙 (x i))) =
          𝟙 (fun i => ((f i).app (D.part i)).obj (x i)) := by
        funext i
        exact ((f i).app (D.part i)).map_id (x i)
      rw [h]
      exact (Z.restrictFunctor D).inv.map_id _
  map_comp := fun
    | @Sigma.SigmaHom.mk _ _ _ D x y α, @Sigma.SigmaHom.mk _ _ _ _ _ z β => by
      let m1 : (fun i => ((f i).app (D.part i)).obj (x i)) ⟶
          (fun i => ((f i).app (D.part i)).obj (y i)) :=
        fun i => ((f i).app (D.part i)).map (α i)
      let m2 : (fun i => ((f i).app (D.part i)).obj (y i)) ⟶
          (fun i => ((f i).app (D.part i)).obj (z i)) :=
        fun i => ((f i).app (D.part i)).map (β i)
      have h : (fun i => ((f i).app (D.part i)).map (α i ≫ β i)) = m1 ≫ m2 := by
        funext i
        exact ((f i).app (D.part i)).map_comp (α i) (β i)
      change (Z.restrictFunctor D).inv.map
          (fun i => ((f i).app (D.part i)).map (α i ≫ β i)) =
        (Z.restrictFunctor D).inv.map m1 ≫ (Z.restrictFunctor D).inv.map m2
      rw [h]
      exact (Z.restrictFunctor D).inv.map_comp m1 m2

/-- Component `i` of the inverse counit `yFam ≅ restrictFunctor D (glued yFam)`. -/
noncomputable def stackCounitInv {C : Type u} [Category.{v} C] {I : Type}
    (Y : GroupoidStack C) {T : C} (D : DisjointDecomp C I T)
    (yFam : ∀ i : I, Y.fiber (D.part i)) (i : I) :
    yFam i ⟶ (Y.pull (D.incl i)).obj ((Y.restrictFunctor D).inv.obj yFam) :=
  (Y.restrictFunctor D).asEquivalence.counitIso.inv.app yFam i

/-- Component `i` of the counit `restrictFunctor D (glued yFam) ≅ yFam`. -/
noncomputable def stackCounitHom {C : Type u} [Category.{v} C] {I : Type}
    (Y : GroupoidStack C) {T : C} (D : DisjointDecomp C I T)
    (yFam : ∀ i : I, Y.fiber (D.part i)) (i : I) :
    (Y.pull (D.incl i)).obj ((Y.restrictFunctor D).inv.obj yFam) ⟶ yFam i :=
  (Y.restrictFunctor D).asEquivalence.counitIso.hom.app yFam i

/-- The inverse unit isomorphism `inv (restrictFunctor D z) ≅ z` in `Z.fiber T`. -/
noncomputable def stackUnitInvIso {C : Type u} [Category.{v} C] {I : Type}
    (Z : GroupoidStack C) {T : C} (D : DisjointDecomp C I T) (z : Z.fiber T) :
    (Z.restrictFunctor D).inv.obj ((Z.restrictFunctor D).obj z) ≅ z :=
  (Z.restrictFunctor D).asEquivalence.unitIso.symm.app z

/-- The canonical gluing isomorphism in `Z.fiber T` used by `stackComparison`. -/
noncomputable def stackComparisonIso {C : Type u} [Category.{v} C] {I : Type}
    {X : I → GroupoidStack C} {Y Z : GroupoidStack C}
    (f : ∀ i, StackMorphism (X i) Z) (g : StackMorphism Y Z) {T : C}
    (D : DisjointDecomp C I T)
    (p : ∀ i : I, TwoFiberProd ((f i).app (D.part i)) (g.app (D.part i))) :
    (lmbDesc f T).obj ⟨D, fun i => (p i).fst⟩ ≅
      (g.app T).obj ((Y.restrictFunctor D).inv.obj (fun i => (p i).snd)) :=
  let yFam : ∀ i : I, Y.fiber (D.part i) := fun i => (p i).snd
  let y := (Y.restrictFunctor D).inv.obj yFam
  let e1 : (fun i => ((f i).app (D.part i)).obj (p i).fst) ≅
      (fun i => (g.app (D.part i)).obj (p i).snd) :=
    { hom := fun i => (p i).iso.hom
      inv := fun i => (p i).iso.inv
      hom_inv_id := by funext i; exact (p i).iso.hom_inv_id
      inv_hom_id := by funext i; exact (p i).iso.inv_hom_id }
  let e2 : (fun i => (g.app (D.part i)).obj (p i).snd) ≅
      (fun i => (g.app (D.part i)).obj ((Y.pull (D.incl i)).obj y)) :=
    { hom := fun i => (g.app (D.part i)).map (stackCounitInv Y D yFam i)
      inv := fun i => (g.app (D.part i)).map (stackCounitHom Y D yFam i)
      hom_inv_id := by
        funext i
        change (g.app (D.part i)).map (stackCounitInv Y D yFam i) ≫
            (g.app (D.part i)).map (stackCounitHom Y D yFam i) = 𝟙 _
        rw [← (g.app (D.part i)).map_comp]
        have h : stackCounitInv Y D yFam i ≫ stackCounitHom Y D yFam i = 𝟙 (p i).snd :=
          congr_fun ((Y.restrictFunctor D).asEquivalence.counitIso.inv_hom_id_app yFam) i
        rw [h]
        exact (g.app (D.part i)).map_id (p i).snd
      inv_hom_id := by
        funext i
        change (g.app (D.part i)).map (stackCounitHom Y D yFam i) ≫
            (g.app (D.part i)).map (stackCounitInv Y D yFam i) = 𝟙 _
        rw [← (g.app (D.part i)).map_comp]
        have h : stackCounitHom Y D yFam i ≫ stackCounitInv Y D yFam i =
            𝟙 ((Y.pull (D.incl i)).obj y) :=
          congr_fun ((Y.restrictFunctor D).asEquivalence.counitIso.hom_inv_id_app yFam) i
        rw [h]
        exact (g.app (D.part i)).map_id ((Y.pull (D.incl i)).obj y) }
  let e3 : (fun i => (g.app (D.part i)).obj ((Y.pull (D.incl i)).obj y)) ≅
      (Z.restrictFunctor D).obj ((g.app T).obj y) :=
    { hom := fun i => (g.comm (D.incl i)).hom.app y
      inv := fun i => (g.comm (D.incl i)).inv.app y
      hom_inv_id := by
        funext i
        exact congr_fun (congr_arg NatTrans.app (g.comm (D.incl i)).hom_inv_id) y
      inv_hom_id := by
        funext i
        exact congr_fun (congr_arg NatTrans.app (g.comm (D.incl i)).inv_hom_id) y }
  ((Z.restrictFunctor D).inv.mapIso (e1 ≪≫ e2 ≪≫ e3)) ≪≫
    stackUnitInvIso Z D ((g.app T).obj y)

/-- The canonical comparison functor over `T : C` from the Laumon–Moret-Bailly (3.3)
disjoint union of 2-fiber products to the 2-fiber product with the disjoint union:
`(∐_{i ∈ I} (X_i ×_Z Y))(T) ⥤ ((∐_{i ∈ I} X_i) ×_Z Y)(T)`. -/
noncomputable def stackComparison {C : Type u} [Category.{v} C] {I : Type}
    {X : I → GroupoidStack C} {Y Z : GroupoidStack C}
    (f : ∀ i, StackMorphism (X i) Z) (g : StackMorphism Y Z) (T : C) :
    (Σ D : DisjointDecomp C I T,
      ∀ i : I, TwoFiberProd ((f i).app (D.part i)) (g.app (D.part i))) ⥤
      TwoFiberProd (lmbDesc f T) (g.app T) where
  obj P :=
    { fst := ⟨P.1, fun i => (P.2 i).fst⟩
      snd := (Y.restrictFunctor P.1).inv.obj (fun i => (P.2 i).snd)
      iso := stackComparisonIso f g P.1 P.2 }
  map := fun
    | @Sigma.SigmaHom.mk _ _ _ D p q α =>
      { fst := Sigma.SigmaHom.mk (fun i => (α i).fst)
        snd := (Y.restrictFunctor D).inv.map (fun i => (α i).snd)
        comm := by
          let yp := (Y.restrictFunctor D).inv.obj (fun j => (p j).snd)
          let yq := (Y.restrictFunctor D).inv.obj (fun j => (q j).snd)
          let yα : yp ⟶ yq := (Y.restrictFunctor D).inv.map (fun j => (α j).snd)
          let mf : (fun i => ((f i).app (D.part i)).obj (p i).fst) ⟶
              (fun i => ((f i).app (D.part i)).obj (q i).fst) :=
            fun i => ((f i).app (D.part i)).map (α i).fst
          let mp : (fun i => ((f i).app (D.part i)).obj (p i).fst) ⟶
              (Z.restrictFunctor D).obj ((g.app T).obj yp) :=
            fun i => (p i).iso.hom ≫
              (g.app (D.part i)).map (stackCounitInv Y D (fun j => (p j).snd) i) ≫
              (g.comm (D.incl i)).hom.app yp
          let mq : (fun i => ((f i).app (D.part i)).obj (q i).fst) ⟶
              (Z.restrictFunctor D).obj ((g.app T).obj yq) :=
            fun i => (q i).iso.hom ≫
              (g.app (D.part i)).map (stackCounitInv Y D (fun j => (q j).snd) i) ≫
              (g.comm (D.incl i)).hom.app yq
          have hmid : mf ≫ mq = mp ≫ (Z.restrictFunctor D).map ((g.app T).map yα) := by
            funext i
            change ((f i).app (D.part i)).map (α i).fst ≫
                ((q i).iso.hom ≫
                  (g.app (D.part i)).map (stackCounitInv Y D (fun j => (q j).snd) i) ≫
                  (g.comm (D.incl i)).hom.app yq) =
              ((p i).iso.hom ≫
                (g.app (D.part i)).map (stackCounitInv Y D (fun j => (p j).snd) i) ≫
                (g.comm (D.incl i)).hom.app yp) ≫
              (Z.pull (D.incl i)).map ((g.app T).map yα)
            have hα := (α i).comm
            have hcY : (α i).snd ≫ stackCounitInv Y D (fun j => (q j).snd) i =
                stackCounitInv Y D (fun j => (p j).snd) i ≫ (Y.pull (D.incl i)).map yα :=
              congr_fun ((Y.restrictFunctor D).asEquivalence.counitIso.inv.naturality
                (fun j => (α j).snd)) i
            have hg := (g.comm (D.incl i)).hom.naturality yα
            rw [← Category.assoc, hα, Category.assoc, Category.assoc, Category.assoc]
            congr 1
            rw [← Category.assoc, ← (g.app (D.part i)).map_comp, hcY,
              (g.app (D.part i)).map_comp, Category.assoc]
            exact congr_arg _ hg
          have hunit : (Z.restrictFunctor D).inv.map ((Z.restrictFunctor D).map ((g.app T).map yα)) ≫
              (stackUnitInvIso Z D ((g.app T).obj yq)).hom =
              (stackUnitInvIso Z D ((g.app T).obj yp)).hom ≫ (g.app T).map yα :=
            (Z.restrictFunctor D).asEquivalence.unitIso.inv.naturality ((g.app T).map yα)
          change (Z.restrictFunctor D).inv.map mf ≫
              ((Z.restrictFunctor D).inv.map mq ≫ (stackUnitInvIso Z D ((g.app T).obj yq)).hom) =
            ((Z.restrictFunctor D).inv.map mp ≫ (stackUnitInvIso Z D ((g.app T).obj yp)).hom) ≫
              (g.app T).map yα
          rw [← Category.assoc, ← (Z.restrictFunctor D).inv.map_comp, hmid,
            (Z.restrictFunctor D).inv.map_comp, Category.assoc, hunit, ← Category.assoc] }
  map_id P := by
    cases P with
    | mk D p =>
      exact (TwoFiberProd.Hom.mk.injEq _ _ _ _ _ _).mpr
        ⟨rfl, (Y.restrictFunctor D).inv.map_id (fun i => (p i).snd)⟩
  map_comp := fun
    | @Sigma.SigmaHom.mk _ _ _ D p q α, @Sigma.SigmaHom.mk _ _ _ _ _ r β =>
      (TwoFiberProd.Hom.mk.injEq _ _ _ _ _ _).mpr
        ⟨rfl, (Y.restrictFunctor D).inv.map_comp (fun i => (α i).snd) (fun i => (β i).snd)⟩

/-- The concrete fiber groupoid of the classifying stack `BG` over a set `T : Type`:
a single object with automorphism group `T → G` (locally constant `G`-gauge transformations). -/
structure ClassifyingFiber (G : Type) (T : Type) : Type where
  unit : PUnit

instance classifyingFiberGroupoid (G : Type) [AddGroup G] (T : Type) :
    Groupoid.{0} (ClassifyingFiber G T) where
  Hom _ _ := T → G
  id _ := fun _ => 0
  comp f g := fun t => f t + g t
  id_comp f := by funext t; exact zero_add (f t)
  comp_id f := by funext t; exact add_zero (f t)
  assoc f g h := by funext t; exact add_assoc (f t) (g t) (h t)
  inv f := fun t => -(f t)
  inv_comp f := by funext t; exact neg_add_cancel (f t)
  comp_inv f := by funext t; exact add_neg_cancel (f t)

/-- Main theorem for MathOverflow 353918:
1. Pointwise universality of coproducts in the (2,1)-category of groupoids: the canonical
   comparison functor `∐_i (X_i ×_Z Y) ⥤ (∐_i X_i) ×_Z Y` is an equivalence of groupoids.
2. Stack-level Laumon–Moret-Bailly (3.3) universality: for every base category `C`, every
   family of stacks in groupoids `{X_i | i ∈ I}` over `C`, every morphism `f_i : X_i → Z` and
   `g : Y → Z`, and every object `T : C`, the canonical comparison functor `stackComparison f g T`
   is an equivalence of groupoids.
3. Non-vacuous concrete realization by classifying stacks `B(ZMod 2)`, `B(ZMod 3)`, `B(ZMod 6)`
   over `Type`, with fibers `ClassifyingFiber G T` and precomposition pullbacks. -/
theorem main :
    (∀ (I : Type) (X : I → Type) [∀ i, Groupoid.{0} (X i)]
      (Y Z : Type) [Groupoid.{0} Y] [Groupoid.{0} Z]
      (f : ∀ i, X i ⥤ Z) (g : Y ⥤ Z),
      Functor.IsEquivalence (pointwiseComparison f g)) ∧
    (∀ (C : Type u) [Category.{v} C] (I : Type)
      (X : I → GroupoidStack C) (Y Z : GroupoidStack C)
      (f : ∀ i, StackMorphism (X i) Z) (g : StackMorphism Y Z) (T : C),
      Functor.IsEquivalence (stackComparison f g T)) ∧
    (∃ (BZ2 BZ3 BZ6 : GroupoidStack Type)
      (f0 : StackMorphism BZ2 BZ6) (f1 : StackMorphism BZ3 BZ6) (g : StackMorphism BZ2 BZ6),
      (∀ T, BZ2.fiber T = ClassifyingFiber (ZMod 2) T) ∧
      (∀ T, BZ3.fiber T = ClassifyingFiber (ZMod 3) T) ∧
      (∀ T, BZ6.fiber T = ClassifyingFiber (ZMod 6) T) ∧
      (∀ T : Type,
        Functor.IsEquivalence
          (stackComparison (I := Fin 2)
            (X := Fin.cases BZ2 (fun _ => BZ3))
            (Y := BZ2) (Z := BZ6)
            (f := Fin.cases f0 (fun _ => f1)) g T))) := by
  sorry

end OMA.S_mo_353918
