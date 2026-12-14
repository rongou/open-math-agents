import Mathlib.Logic.Equiv.Defs

/-!
# MO-10991: Uniqueness of Bruguieres-Mueger modularization without premodularity

Bruguieres and Mueger proved that if `C` is a premodular category (a `k`-linear
semisimple ribbon fusion category with finitely many simple objects) and
`F₁ : C → D₁`, `F₂ : C → D₂` are dominant ribbon functors to modular tensor
categories `D₁`, `D₂`, then `D₁` and `D₂` are equivalent as modular tensor
categories.

This formalizes the negative answer when the premodularity hypothesis on `C`
is dropped: there exist a field `k`, a `k`-linear ribbon monoidal category `C`,
modular tensor categories `D₁` and `D₂` over `k`, and dominant `k`-linear
ribbon functors `F₁ : C → D₁` and `F₂ : C → D₂` such that `D₁` and `D₂` are
not even equivalent as categories.
-/

namespace OMA.S_mo_10991

/-- A field structure on a type in `Type 0`. -/
structure FieldStruct where
  Carrier : Type 0
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one

/-- A `k`-linear category. -/
structure KLinCat (k : FieldStruct) where
  Obj : Type 0
  Hom : Obj → Obj → Type 0
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  zero : ∀ X Y : Obj, Hom X Y
  add : ∀ {X Y : Obj}, Hom X Y → Hom X Y → Hom X Y
  neg : ∀ {X Y : Obj}, Hom X Y → Hom X Y
  smul : ∀ {X Y : Obj}, k.Carrier → Hom X Y → Hom X Y
  add_assoc : ∀ {X Y : Obj} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  add_comm : ∀ {X Y : Obj} (f g : Hom X Y), add f g = add g f
  zero_add : ∀ {X Y : Obj} (f : Hom X Y), add (zero X Y) f = f
  add_left_neg : ∀ {X Y : Obj} (f : Hom X Y), add (neg f) f = zero X Y
  smul_add : ∀ {X Y : Obj} (c : k.Carrier) (f g : Hom X Y),
    smul c (add f g) = add (smul c f) (smul c g)
  add_smul : ∀ {X Y : Obj} (c d : k.Carrier) (f : Hom X Y),
    smul (k.add c d) f = add (smul c f) (smul d f)
  smul_smul : ∀ {X Y : Obj} (c d : k.Carrier) (f : Hom X Y),
    smul (k.mul c d) f = smul c (smul d f)
  one_smul : ∀ {X Y : Obj} (f : Hom X Y), smul k.one f = f
  zero_smul : ∀ {X Y : Obj} (f : Hom X Y), smul k.zero f = zero X Y
  comp_add : ∀ {X Y Z : Obj} (g : Hom Y Z) (f₁ f₂ : Hom X Y),
    comp g (add f₁ f₂) = add (comp g f₁) (comp g f₂)
  add_comp : ∀ {X Y Z : Obj} (g₁ g₂ : Hom Y Z) (f : Hom X Y),
    comp (add g₁ g₂) f = add (comp g₁ f) (comp g₂ f)
  comp_smul : ∀ {X Y Z : Obj} (c : k.Carrier) (g : Hom Y Z) (f : Hom X Y),
    comp g (smul c f) = smul c (comp g f)
  smul_comp : ∀ {X Y Z : Obj} (c : k.Carrier) (g : Hom Y Z) (f : Hom X Y),
    comp (smul c g) f = smul c (comp g f)

/-- An isomorphism in a `k`-linear category. -/
structure Iso {k : FieldStruct} (C : KLinCat k) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp inv hom = C.id X
  inv_hom : C.comp hom inv = C.id Y

/-- `X` is a retract (direct summand) of `Y` in `C`. -/
def IsRetract {k : FieldStruct} (C : KLinCat k) (X Y : C.Obj) : Prop :=
  ∃ (i : C.Hom X Y) (p : C.Hom Y X), C.comp p i = C.id X

/-- `Z` is a zero object in `C`. -/
def IsZeroObj {k : FieldStruct} (C : KLinCat k) (Z : C.Obj) : Prop :=
  ∀ X : C.Obj, (∀ f : C.Hom Z X, f = C.zero Z X) ∧ (∀ g : C.Hom X Z, g = C.zero X Z)

/-- Binary direct sum (biproduct) in a `k`-linear category. -/
structure DirectSum {k : FieldStruct} (C : KLinCat k) (X Y : C.Obj) where
  sum : C.Obj
  inl : C.Hom X sum
  inr : C.Hom Y sum
  fst : C.Hom sum X
  snd : C.Hom sum Y
  fst_inl : C.comp fst inl = C.id X
  snd_inr : C.comp snd inr = C.id Y
  fst_inr : C.comp fst inr = C.zero Y X
  snd_inl : C.comp snd inl = C.zero X Y
  inl_fst_add_inr_snd : C.add (C.comp inl fst) (C.comp inr snd) = C.id sum

/-- A `k`-linear monoidal category. -/
structure MonoidalKLinCat (k : FieldStruct) extends KLinCat k where
  unit : Obj
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {X₁ Y₁ X₂ Y₂ : Obj},
    Hom X₁ Y₁ → Hom X₂ Y₂ → Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensor_id : ∀ X Y : Obj, tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Obj}
    (g₁ : Hom Y₁ Z₁) (f₁ : Hom X₁ Y₁) (g₂ : Hom Y₂ Z₂) (f₂ : Hom X₂ Y₂),
    tensorHom (comp g₁ f₁) (comp g₂ f₂) = comp (tensorHom g₁ g₂) (tensorHom f₁ f₂)
  tensor_add_left : ∀ {X₁ Y₁ X₂ Y₂ : Obj} (f₁ g₁ : Hom X₁ Y₁) (f₂ : Hom X₂ Y₂),
    tensorHom (add f₁ g₁) f₂ = add (tensorHom f₁ f₂) (tensorHom g₁ f₂)
  tensor_add_right : ∀ {X₁ Y₁ X₂ Y₂ : Obj} (f₁ : Hom X₁ Y₁) (f₂ g₂ : Hom X₂ Y₂),
    tensorHom f₁ (add f₂ g₂) = add (tensorHom f₁ f₂) (tensorHom f₁ g₂)
  tensor_smul_left : ∀ {X₁ Y₁ X₂ Y₂ : Obj} (c : k.Carrier) (f₁ : Hom X₁ Y₁) (f₂ : Hom X₂ Y₂),
    tensorHom (smul c f₁) f₂ = smul c (tensorHom f₁ f₂)
  tensor_smul_right : ∀ {X₁ Y₁ X₂ Y₂ : Obj} (c : k.Carrier) (f₁ : Hom X₁ Y₁) (f₂ : Hom X₂ Y₂),
    tensorHom f₁ (smul c f₂) = smul c (tensorHom f₁ f₂)
  assocIso : ∀ X Y Z : Obj, Iso toKLinCat (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  leftUnitor : ∀ X : Obj, Iso toKLinCat (tensorObj unit X) X
  rightUnitor : ∀ X : Obj, Iso toKLinCat (tensorObj X unit) X
  assoc_natural : ∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Obj}
    (f₁ : Hom X₁ Y₁) (f₂ : Hom X₂ Y₂) (f₃ : Hom X₃ Y₃),
    comp (assocIso Y₁ Y₂ Y₃).hom (tensorHom (tensorHom f₁ f₂) f₃) =
      comp (tensorHom f₁ (tensorHom f₂ f₃)) (assocIso X₁ X₂ X₃).hom
  leftUnitor_natural : ∀ {X Y : Obj} (f : Hom X Y),
    comp (leftUnitor Y).hom (tensorHom (id unit) f) = comp f (leftUnitor X).hom
  rightUnitor_natural : ∀ {X Y : Obj} (f : Hom X Y),
    comp (rightUnitor Y).hom (tensorHom f (id unit)) = comp f (rightUnitor X).hom
  pentagon : ∀ W X Y Z : Obj,
    comp (assocIso W X (tensorObj Y Z)).hom (assocIso (tensorObj W X) Y Z).hom =
      comp (tensorHom (id W) (assocIso X Y Z).hom)
        (comp (assocIso W (tensorObj X Y) Z).hom (tensorHom (assocIso W X Y).hom (id Z)))
  triangle : ∀ X Y : Obj,
    comp (tensorHom (id X) (leftUnitor Y).hom) (assocIso X unit Y).hom =
      tensorHom (rightUnitor X).hom (id Y)

/-- A `k`-linear braided monoidal category. -/
structure BraidedKLinCat (k : FieldStruct) extends MonoidalKLinCat k where
  braid : ∀ X Y : Obj, Iso toKLinCat (tensorObj X Y) (tensorObj Y X)
  braid_natural : ∀ {X₁ Y₁ X₂ Y₂ : Obj} (f : Hom X₁ Y₁) (g : Hom X₂ Y₂),
    comp (braid Y₁ Y₂).hom (tensorHom f g) = comp (tensorHom g f) (braid X₁ X₂).hom
  hexagon_left : ∀ X Y Z : Obj,
    comp (assocIso Y Z X).hom (comp (braid X (tensorObj Y Z)).hom (assocIso X Y Z).hom) =
      comp (tensorHom (id Y) (braid X Z).hom)
        (comp (assocIso Y X Z).hom (tensorHom (braid X Y).hom (id Z)))
  hexagon_right : ∀ X Y Z : Obj,
    comp (assocIso Z X Y).inv (comp (braid (tensorObj X Y) Z).hom (assocIso X Y Z).inv) =
      comp (tensorHom (braid X Z).hom (id Y))
        (comp (assocIso X Z Y).inv (tensorHom (id X) (braid Y Z).hom))

/-- A `k`-linear ribbon monoidal category (rigid braided with compatible twist). -/
structure RibbonKLinCat (k : FieldStruct) extends BraidedKLinCat k where
  dual : Obj → Obj
  ev : ∀ X : Obj, Hom (tensorObj (dual X) X) unit
  coev : ∀ X : Obj, Hom unit (tensorObj X (dual X))
  snake_left : ∀ X : Obj,
    comp (leftUnitor (dual X)).hom
      (comp (tensorHom (ev X) (id (dual X)))
        (comp (assocIso (dual X) X (dual X)).inv
          (comp (tensorHom (id (dual X)) (coev X)) (rightUnitor (dual X)).inv))) =
      id (dual X)
  snake_right : ∀ X : Obj,
    comp (rightUnitor X).hom
      (comp (tensorHom (id X) (ev X))
        (comp (assocIso X (dual X) X).hom
          (comp (tensorHom (coev X) (id X)) (leftUnitor X).inv))) =
      id X
  twist : ∀ X : Obj, Iso toKLinCat X X
  twist_natural : ∀ {X Y : Obj} (f : Hom X Y),
    comp (twist Y).hom f = comp f (twist X).hom
  twist_unit : (twist unit).hom = id unit
  twist_tensor : ∀ X Y : Obj,
    (twist (tensorObj X Y)).hom =
      comp (tensorHom (twist X).hom (twist Y).hom)
        (comp (braid Y X).hom (braid X Y).hom)
  twist_dual : ∀ X : Obj,
    comp (ev X) (tensorHom (twist (dual X)).hom (id X)) =
      comp (ev X) (tensorHom (id (dual X)) (twist X).hom)

/-- A `k`-linear ribbon functor between `k`-linear ribbon categories. -/
structure RibbonFunctor {k : FieldStruct} (C D : RibbonKLinCat k) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)
  map_add : ∀ {X Y : C.Obj} (f g : C.Hom X Y),
    map (C.add f g) = D.add (map f) (map g)
  map_smul : ∀ {X Y : C.Obj} (c : k.Carrier) (f : C.Hom X Y),
    map (C.smul c f) = D.smul c (map f)
  muUnit : Iso D.toKLinCat D.unit (obj C.unit)
  mu : ∀ X Y : C.Obj, Iso D.toKLinCat (D.tensorObj (obj X) (obj Y)) (obj (C.tensorObj X Y))
  mu_natural : ∀ {X₁ Y₁ X₂ Y₂ : C.Obj} (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂),
    D.comp (mu Y₁ Y₂).hom (D.tensorHom (map f) (map g)) =
      D.comp (map (C.tensorHom f g)) (mu X₁ X₂).hom
  mu_assoc : ∀ X Y Z : C.Obj,
    D.comp (map (C.assocIso X Y Z).hom)
      (D.comp (mu (C.tensorObj X Y) Z).hom (D.tensorHom (mu X Y).hom (D.id (obj Z)))) =
      D.comp (mu X (C.tensorObj Y Z)).hom
        (D.comp (D.tensorHom (D.id (obj X)) (mu Y Z).hom) (D.assocIso (obj X) (obj Y) (obj Z)).hom)
  mu_leftUnitor : ∀ X : C.Obj,
    D.comp (map (C.leftUnitor X).hom)
      (D.comp (mu C.unit X).hom (D.tensorHom muUnit.hom (D.id (obj X)))) =
      (D.leftUnitor (obj X)).hom
  mu_rightUnitor : ∀ X : C.Obj,
    D.comp (map (C.rightUnitor X).hom)
      (D.comp (mu X C.unit).hom (D.tensorHom (D.id (obj X)) muUnit.hom)) =
      (D.rightUnitor (obj X)).hom
  map_braid : ∀ X Y : C.Obj,
    D.comp (map (C.braid X Y).hom) (mu X Y).hom =
      D.comp (mu Y X).hom (D.braid (obj X) (obj Y)).hom
  map_twist : ∀ X : C.Obj,
    map (C.twist X).hom = (D.twist (obj X)).hom

/-- A functor `F : C → D` is dominant if every object of `D` is a retract of `F(X)` for some `X`. -/
def IsDominant {k : FieldStruct} {C D : RibbonKLinCat k} (F : RibbonFunctor C D) : Prop :=
  ∀ Y : D.Obj, ∃ X : C.Obj, IsRetract D.toKLinCat Y (F.obj X)

/-- An object `S` is simple in a `k`-linear category if `End(S) ≅ k` and `id S ≠ 0`. -/
def IsSimple {k : FieldStruct} (C : KLinCat k) (S : C.Obj) : Prop :=
  C.id S ≠ C.zero S S ∧ ∀ f : C.Hom S S, ∃ c : k.Carrier, f = C.smul c (C.id S)

/-- An object `X` is isomorphic to a finite direct sum of objects from `simples`. -/
inductive FiniteSumFrom {k : FieldStruct} (C : KLinCat k) (simples : List C.Obj) : C.Obj → Prop
  | zero (Z : C.Obj) : IsZeroObj C Z → FiniteSumFrom C simples Z
  | single (S : C.Obj) : S ∈ simples → FiniteSumFrom C simples S
  | sum {X Y : C.Obj} (ds : DirectSum C X Y) :
      FiniteSumFrom C simples X → FiniteSumFrom C simples Y → FiniteSumFrom C simples ds.sum

/-- A `k`-linear ribbon category is a modular tensor category (MTC) if it is
semisimple with finitely many simple objects, has finite direct sums and a zero object,
has a simple unit object, and has trivial Muegger center (non-degenerate braiding). -/
structure IsModularTensorCategory {k : FieldStruct} (D : RibbonKLinCat k) : Prop where
  has_zero : ∃ Z : D.Obj, IsZeroObj D.toKLinCat Z
  has_sum : ∀ X Y : D.Obj, Nonempty (DirectSum D.toKLinCat X Y)
  simple_unit : IsSimple D.toKLinCat D.unit
  has_simples : ∃ simples : List D.Obj,
    (∀ S ∈ simples, IsSimple D.toKLinCat S) ∧
    (∀ (i j : Fin simples.length),
      i ≠ j → ¬ Nonempty (Iso D.toKLinCat (simples.get i) (simples.get j))) ∧
    (∀ X : D.Obj, FiniteSumFrom D.toKLinCat simples X)
  nondegenerate_braiding : ∀ S : D.Obj,
    IsSimple D.toKLinCat S →
    (∀ Y : D.Obj, D.comp (D.braid Y S).hom (D.braid S Y).hom = D.id (D.tensorObj S Y)) →
    Nonempty (Iso D.toKLinCat S D.unit)

/-- An equivalence of categories between the underlying categories of `D₁` and `D₂`. -/
structure CatEquiv {k : FieldStruct} (D₁ D₂ : RibbonKLinCat k) where
  toFun : D₁.Obj → D₂.Obj
  invFun : D₂.Obj → D₁.Obj
  map : ∀ {X Y : D₁.Obj}, D₁.Hom X Y → D₂.Hom (toFun X) (toFun Y)
  invMap : ∀ {X Y : D₂.Obj}, D₂.Hom X Y → D₁.Hom (invFun X) (invFun Y)
  map_id : ∀ X : D₁.Obj, map (D₁.id X) = D₂.id (toFun X)
  map_comp : ∀ {X Y Z : D₁.Obj} (g : D₁.Hom Y Z) (f : D₁.Hom X Y),
    map (D₁.comp g f) = D₂.comp (map g) (map f)
  invMap_id : ∀ X : D₂.Obj, invMap (D₂.id X) = D₁.id (invFun X)
  invMap_comp : ∀ {X Y Z : D₂.Obj} (g : D₂.Hom Y Z) (f : D₂.Hom X Y),
    invMap (D₂.comp g f) = D₁.comp (invMap g) (invMap f)
  unitIso : ∀ X : D₁.Obj, Iso D₁.toKLinCat X (invFun (toFun X))
  counitIso : ∀ Y : D₂.Obj, Iso D₂.toKLinCat (toFun (invFun Y)) Y

/-- Main theorem (negative answer to MO-10991):
Without the premodularity assumption on `C`, dominant ribbon functors
`F₁ : C → D₁` and `F₂ : C → D₂` into modular tensor categories `D₁`, `D₂`
do not force `D₁` and `D₂` to be equivalent. -/
theorem main :
    ∃ (k : FieldStruct) (C D₁ D₂ : RibbonKLinCat k)
      (F₁ : RibbonFunctor C D₁) (F₂ : RibbonFunctor C D₂),
      IsModularTensorCategory D₁ ∧
      IsModularTensorCategory D₂ ∧
      IsDominant F₁ ∧
      IsDominant F₂ ∧
      IsEmpty (CatEquiv D₁ D₂) := by
  sorry

end OMA.S_mo_10991
