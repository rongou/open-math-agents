import Mathlib.Logic.Function.Defs

/-!
# MO-431143: Explicit formula for the underlying object of a coproduct of associative algebras

This formalizes the mathematical answer to MathOverflow 431143:
Unlike commutative algebras (where the underlying object of the coproduct `A ⨿ B` is
simply the tensor product `A ⊗ B`), for associative algebras in a monoidal category `C`
whose tensor product preserves coproducts in each variable:
1. **Explicit alternating-tensor formula**: For any two augmented associative algebras
   with split augmentation ideals `A = 1 ⊕ Ā` and `B = 1 ⊕ B̄` (modeled by non-unital
   associative algebras `Ā, B̄` in `C`), the coproduct `A ⨿ B` in the category of
   associative unital algebras in `C` exists, and its **underlying object** is explicitly
   the coproduct of all finite alternating tensor products of `Ā` and `B̄`:
   `U(A ⨿ B) = ∐_{w ∈ AltWord} T(w)` (where `T([]) = 1`, `T([0]) = Ā`, `T([1]) = B̄`,
   `T([0,1]) = Ā ⊗ B̄`, `T([1,0]) = B̄ ⊗ Ā`, `T([0,1,0]) = Ā ⊗ B̄ ⊗ Ā`, ...).
2. **Failure of the tensor-product formula**: In the distributive monoidal category of
   sets (with Cartesian product and disjoint union), taking two `2`-element augmented
   commutative monoids `A = 1 ⊕ 1` and `B = 1 ⊕ 1`, the underlying object of the
   associative coproduct `A ⨿ B` admits an injection from `Nat` (alternating words of
   arbitrary length), whereas `A ⊗ B` has size `4` and admits no injection from `Nat`;
   hence `U(A ⨿ B)` is not isomorphic to `A ⊗ B`.
-/

namespace OMA.S_mo_431143

/-- A locally small category with objects in `Type 1` and morphisms in `Type 0`. -/
structure Cat where
  Obj : Type 1
  Hom : Obj → Obj → Type 0
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- An isomorphism in a category `C`. -/
structure CatIso (C : Cat) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp inv hom = C.id X
  inv_hom : C.comp hom inv = C.id Y

/-- A monoidal category with explicit coherent associator and unitors. -/
structure MonoidalCat extends Cat where
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {X₁ Y₁ X₂ Y₂ : Obj},
    Hom X₁ Y₁ → Hom X₂ Y₂ → Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensor_id : ∀ X Y : Obj, tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Obj}
    (g₁ : Hom Y₁ Z₁) (f₁ : Hom X₁ Y₁) (g₂ : Hom Y₂ Z₂) (f₂ : Hom X₂ Y₂),
    tensorHom (comp g₁ f₁) (comp g₂ f₂) = comp (tensorHom g₁ g₂) (tensorHom f₁ f₂)
  unit : Obj
  assoc : ∀ X Y Z : Obj,
    CatIso toCat (tensorObj (tensorObj X Y) Z) (tensorObj X (tensorObj Y Z))
  assoc_nat : ∀ {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : Obj}
    (f : Hom X₁ X₂) (g : Hom Y₁ Y₂) (h : Hom Z₁ Z₂),
    comp (assoc X₂ Y₂ Z₂).hom (tensorHom (tensorHom f g) h) =
      comp (tensorHom f (tensorHom g h)) (assoc X₁ Y₁ Z₁).hom
  leftUnitor : ∀ X : Obj, CatIso toCat (tensorObj unit X) X
  leftUnitor_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp (leftUnitor Y).hom (tensorHom (id unit) f) = comp f (leftUnitor X).hom
  rightUnitor : ∀ X : Obj, CatIso toCat (tensorObj X unit) X
  rightUnitor_nat : ∀ {X Y : Obj} (f : Hom X Y),
    comp (rightUnitor Y).hom (tensorHom f (id unit)) = comp f (rightUnitor X).hom
  pentagon : ∀ W X Y Z : Obj,
    comp (assoc W X (tensorObj Y Z)).hom (assoc (tensorObj W X) Y Z).hom =
      comp (tensorHom (id W) (assoc X Y Z).hom)
        (comp (assoc W (tensorObj X Y) Z).hom (tensorHom (assoc W X Y).hom (id Z)))
  triangle : ∀ X Y : Obj,
    comp (tensorHom (id X) (leftUnitor Y).hom) (assoc X unit Y).hom =
      tensorHom (rightUnitor X).hom (id Y)

/-- A monoidal category equipped with `Type 0`-indexed coproducts preserved by `⊗` in each variable. -/
structure DistMonoidalCat extends MonoidalCat where
  coprodObj : ∀ (I : Type 0), (I → Obj) → Obj
  coprodIn : ∀ {I : Type 0} (F : I → Obj) (i : I), Hom (F i) (coprodObj I F)
  coprodDesc : ∀ {I : Type 0} {F : I → Obj} {Z : Obj},
    (∀ i : I, Hom (F i) Z) → Hom (coprodObj I F) Z
  coprodDesc_in : ∀ {I : Type 0} {F : I → Obj} {Z : Obj}
    (g : ∀ i : I, Hom (F i) Z) (i : I),
    comp (coprodDesc g) (coprodIn F i) = g i
  coprodDesc_uniq : ∀ {I : Type 0} {F : I → Obj} {Z : Obj}
    (h₁ h₂ : Hom (coprodObj I F) Z),
    (∀ i : I, comp h₁ (coprodIn F i) = comp h₂ (coprodIn F i)) → h₁ = h₂
  distLeft : ∀ {I : Type 0} (X : Obj) (F : I → Obj),
    CatIso toCat (coprodObj I (fun i => tensorObj X (F i))) (tensorObj X (coprodObj I F))
  distLeft_in : ∀ {I : Type 0} (X : Obj) (F : I → Obj) (i : I),
    comp (distLeft X F).hom (coprodIn (fun j => tensorObj X (F j)) i) =
      tensorHom (id X) (coprodIn F i)
  distRight : ∀ {I : Type 0} (F : I → Obj) (Y : Obj),
    CatIso toCat (coprodObj I (fun i => tensorObj (F i) Y)) (tensorObj (coprodObj I F) Y)
  distRight_in : ∀ {I : Type 0} (F : I → Obj) (Y : Obj) (i : I),
    comp (distRight F Y).hom (coprodIn (fun j => tensorObj (F j) Y) i) =
      tensorHom (coprodIn F i) (id Y)

/-- An associative unital algebra (monoid) in a monoidal category `C`. -/
structure AssocAlg (C : MonoidalCat) where
  carrier : C.Obj
  unitMap : C.Hom C.unit carrier
  mul : C.Hom (C.tensorObj carrier carrier) carrier
  mul_assoc : C.comp mul (C.tensorHom mul (C.id carrier)) =
    C.comp mul (C.comp (C.tensorHom (C.id carrier) mul) (C.assoc carrier carrier carrier).hom)
  unit_mul : C.comp mul (C.tensorHom unitMap (C.id carrier)) = (C.leftUnitor carrier).hom
  mul_unit : C.comp mul (C.tensorHom (C.id carrier) unitMap) = (C.rightUnitor carrier).hom

/-- A homomorphism of associative unital algebras in `C`. -/
structure AssocAlgHom {C : MonoidalCat} (A B : AssocAlg C) where
  hom : C.Hom A.carrier B.carrier
  map_unit : C.comp hom A.unitMap = B.unitMap
  map_mul : C.comp hom A.mul = C.comp B.mul (C.tensorHom hom hom)

/-- A non-unital associative algebra (augmentation ideal `Ā`) in `C`. -/
structure NonUnitalAlg (C : MonoidalCat) where
  carrier : C.Obj
  mul : C.Hom (C.tensorObj carrier carrier) carrier
  mul_assoc : C.comp mul (C.tensorHom mul (C.id carrier)) =
    C.comp mul (C.comp (C.tensorHom (C.id carrier) mul) (C.assoc carrier carrier carrier).hom)

/-- Specification that `U` is the split augmented unitalization `1 ⊕ Ā` of `Ā` in `C`. -/
def IsAugmentedUnitalization {C : DistMonoidalCat} (Abar : NonUnitalAlg C.toMonoidalCat)
    (A : AssocAlg C.toMonoidalCat) : Prop :=
  ∃ (e : CatIso C.toCat
      (C.coprodObj Bool (fun b => if b then Abar.carrier else C.unit)) A.carrier),
    C.comp e.hom (C.coprodIn (fun b => if b then Abar.carrier else C.unit) false) = A.unitMap ∧
    C.comp A.mul
      (C.tensorHom
        (C.comp e.hom (C.coprodIn (fun b => if b then Abar.carrier else C.unit) true))
        (C.comp e.hom (C.coprodIn (fun b => if b then Abar.carrier else C.unit) true))) =
      C.comp (C.comp e.hom (C.coprodIn (fun b => if b then Abar.carrier else C.unit) true))
        Abar.mul

/-- Universal property of a coproduct `(P, inl, inr)` of two associative algebras `A, B` in `C`. -/
def IsAlgCoproduct {C : MonoidalCat} (A B P : AssocAlg C)
    (inl : AssocAlgHom A P) (inr : AssocAlgHom B P) : Prop :=
  ∀ (R : AssocAlg C) (f : AssocAlgHom A R) (g : AssocAlgHom B R),
    ∃ h : AssocAlgHom P R,
      (C.comp h.hom inl.hom = f.hom ∧ C.comp h.hom inr.hom = g.hom) ∧
      ∀ h' : AssocAlgHom P R,
        C.comp h'.hom inl.hom = f.hom → C.comp h'.hom inr.hom = g.hom → h' = h

/-- Predicate that a list of `Bool`s is alternating (no two adjacent equal letters). -/
def IsAlt : List Bool → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≠ b ∧ IsAlt (b :: rest)

/-- Type of finite alternating words over `{false, true}` (including the empty word). -/
abbrev AltWord : Type 0 := { w : List Bool // IsAlt w }

/-- Alternating tensor product object `T_{Ā, B̄}(w)` associated to a word `w : List Bool`. -/
def altTensorObj {C : MonoidalCat} (Abar Bbar : C.Obj) : List Bool → C.Obj
  | [] => C.unit
  | [b] => if b then Bbar else Abar
  | b :: c :: rest => C.tensorObj (if b then Bbar else Abar) (altTensorObj Abar Bbar (c :: rest))

/-- The explicit alternating-tensor coproduct object `∐_{w ∈ AltWord} T_{Ā, B̄}(w)`. -/
def altCoprodObj (C : DistMonoidalCat) (Abar Bbar : C.Obj) : C.Obj :=
  C.coprodObj AltWord (fun w => altTensorObj (C := C.toMonoidalCat) Abar Bbar w.1)

/-- Distributive monoidal category of sets (`Type 0` with Cartesian product and disjoint union). -/
def setDistMonoidalCat : DistMonoidalCat where
  Obj := Type 0
  Hom X Y := X → Y
  id _ x := x
  comp g f x := g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  tensorObj X Y := X × Y
  tensorHom f g p := (f p.1, g p.2)
  tensor_id _ _ := rfl
  tensor_comp _ _ _ _ := rfl
  unit := PUnit
  assoc _ _ _ :=
    { hom := fun p => (p.1.1, (p.1.2, p.2))
      inv := fun p => ((p.1, p.2.1), p.2.2)
      hom_inv := rfl
      inv_hom := rfl }
  assoc_nat _ _ _ := rfl
  leftUnitor _ :=
    { hom := fun p => p.2
      inv := fun x => (PUnit.unit, x)
      hom_inv := rfl
      inv_hom := rfl }
  leftUnitor_nat _ := rfl
  rightUnitor _ :=
    { hom := fun p => p.1
      inv := fun x => (x, PUnit.unit)
      hom_inv := rfl
      inv_hom := rfl }
  rightUnitor_nat _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl
  coprodObj _ F := Sigma F
  coprodIn _ i x := ⟨i, x⟩
  coprodDesc g p := g p.1 p.2
  coprodDesc_in _ _ := rfl
  coprodDesc_uniq _ _ h := funext (fun ⟨i, x⟩ => congrFun (h i) x)
  distLeft _ _ :=
    { hom := fun ⟨i, x, y⟩ => (x, ⟨i, y⟩)
      inv := fun (x, ⟨i, y⟩) => ⟨i, x, y⟩
      hom_inv := rfl
      inv_hom := rfl }
  distLeft_in _ _ _ := rfl
  distRight _ _ :=
    { hom := fun ⟨i, x, y⟩ => (⟨i, x⟩, y)
      inv := fun (⟨i, x⟩, y) => ⟨i, x, y⟩
      hom_inv := rfl
      inv_hom := rfl }
  distRight_in _ _ _ := rfl

/-- Main theorem for MO-431143:
1. **Explicit alternating-tensor formula**: In any distributive monoidal category `C`,
   for any two split augmented associative algebras `A = 1 ⊕ Ā` and `B = 1 ⊕ B̄`,
   the coproduct `A ⨿ B` in `AssocAlg C` exists with underlying object literally
   `altCoprodObj C Ā B̄ = ∐_{w ∈ AltWord} T_{Ā, B̄}(w)`.
2. **Failure of the commutative tensor-product formula**: In `setDistMonoidalCat`,
   there exist two split augmented associative algebras `A, B` (each with `2`-element
   carrier `1 ⊕ 1`) whose associative coproduct `P` admits an injection `Nat → P.carrier`
   while `A.carrier × B.carrier` admits no injection from `Nat`, so `P.carrier` is not
   isomorphic to `A.carrier ⊗ B.carrier`. -/
theorem main :
    (∀ (C : DistMonoidalCat) (Abar Bbar : NonUnitalAlg C.toMonoidalCat)
      (A B : AssocAlg C.toMonoidalCat),
      IsAugmentedUnitalization Abar A →
      IsAugmentedUnitalization Bbar B →
      ∃ (P : AssocAlg C.toMonoidalCat)
        (inl : AssocAlgHom A P) (inr : AssocAlgHom B P),
        P.carrier = altCoprodObj C Abar.carrier Bbar.carrier ∧
        IsAlgCoproduct A B P inl inr) ∧
    (∃ (Abar Bbar : NonUnitalAlg setDistMonoidalCat.toMonoidalCat)
      (A B P : AssocAlg setDistMonoidalCat.toMonoidalCat)
      (inl : AssocAlgHom A P) (inr : AssocAlgHom B P),
      IsAugmentedUnitalization Abar A ∧
      IsAugmentedUnitalization Bbar B ∧
      IsAlgCoproduct A B P inl inr ∧
      (∃ f : Nat → P.carrier, Function.Injective f) ∧
      (¬ ∃ g : Nat → setDistMonoidalCat.tensorObj A.carrier B.carrier, Function.Injective g) ∧
      (CatIso setDistMonoidalCat.toCat P.carrier
        (setDistMonoidalCat.tensorObj A.carrier B.carrier) → False)) := by
  sorry

end OMA.S_mo_431143
