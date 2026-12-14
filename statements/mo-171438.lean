/-
Copyright 2026 Open Math Agents.
Formalization of MathOverflow 171438:
The category of M-flows (discrete dynamical systems for a monoid M) on a category C
is strictly isomorphic to the functor category Func(BM, C), where BM is the
one-object delooping category of M, specialized concretely to N-flows in Set.
Source: https://mathoverflow.net/questions/171438
-/

import Mathlib.Init

namespace OMA.S_mo_171438

/-- Concrete monoid structure. -/
structure MonoidStruct where
  Carrier : Type
  mul : Carrier → Carrier → Carrier
  one : Carrier
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a

/-- Concrete category with objects in Type 1 and morphisms in Type. -/
structure SmallCat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- Concrete category of sets (types and functions). -/
def setCat : SmallCat where
  Obj := Type
  Hom A B := A → B
  id _ x := x
  comp f g x := g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- One-object delooping category BM associated to a monoid M. -/
def deloopingCat (M : MonoidStruct) : SmallCat where
  Obj := PUnit
  Hom _ _ := M.Carrier
  id _ := M.one
  comp := M.mul
  id_comp := M.one_mul
  comp_id := M.mul_one
  comp_assoc := M.mul_assoc

/-- Functor between categories. -/
structure CatFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- Natural transformation between functors F, G : C -> D. -/
structure NatTrans {C D : SmallCat} (F G : CatFunctor C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (F.map f) (app Y) = D.comp (app X) (G.map f)

/-- Identity natural transformation. -/
def NatTrans.id {C D : SmallCat} (F : CatFunctor C D) : NatTrans F F where
  app X := D.id (F.obj X)
  naturality f := by rw [D.comp_id, D.id_comp]

/-- Vertical composition of natural transformations. -/
def NatTrans.vcomp {C D : SmallCat} {F G H : CatFunctor C D}
    (α : NatTrans F G) (β : NatTrans G H) : NatTrans F H where
  app X := D.comp (α.app X) (β.app X)
  naturality f := by
    rw [← D.comp_assoc, α.naturality, D.comp_assoc, β.naturality, ← D.comp_assoc]

/-- An M-flow over a category C: an object X of C equipped with a monoid action of M. -/
structure MonoidFlow (M : MonoidStruct) (C : SmallCat) where
  obj : C.Obj
  act : M.Carrier → C.Hom obj obj
  act_one : act M.one = C.id obj
  act_mul : ∀ g h : M.Carrier, act (M.mul g h) = C.comp (act g) (act h)

/-- Equivariant morphism of M-flows over C. -/
structure FlowHom {M : MonoidStruct} {C : SmallCat} (X Y : MonoidFlow M C) where
  hom : C.Hom X.obj Y.obj
  equivariant : ∀ g : M.Carrier, C.comp (X.act g) hom = C.comp hom (Y.act g)

/-- Identity morphism of an M-flow. -/
def FlowHom.id {M : MonoidStruct} {C : SmallCat} (X : MonoidFlow M C) : FlowHom X X where
  hom := C.id X.obj
  equivariant g := by rw [C.comp_id, C.id_comp]

/-- Composition of M-flow morphisms. -/
def FlowHom.comp {M : MonoidStruct} {C : SmallCat} {X Y Z : MonoidFlow M C}
    (φ : FlowHom X Y) (ψ : FlowHom Y Z) : FlowHom X Z where
  hom := C.comp φ.hom ψ.hom
  equivariant g := by
    rw [← C.comp_assoc, φ.equivariant, C.comp_assoc, ψ.equivariant, ← C.comp_assoc]

/-- Canonical object map Flow(M, C) -> Func(BM, C). -/
def flowToFunctor {M : MonoidStruct} {C : SmallCat} (X : MonoidFlow M C) :
    CatFunctor (deloopingCat M) C where
  obj _ := X.obj
  map g := X.act g
  map_id _ := X.act_one
  map_comp g h := X.act_mul g h

/-- Canonical object map Func(BM, C) -> Flow(M, C). -/
def functorToFlow {M : MonoidStruct} {C : SmallCat} (F : CatFunctor (deloopingCat M) C) :
    MonoidFlow M C where
  obj := F.obj PUnit.unit
  act g := F.map (X := PUnit.unit) (Y := PUnit.unit) g
  act_one := F.map_id PUnit.unit
  act_mul g h := F.map_comp g h

/-- Canonical morphism map FlowHom X Y -> NatTrans (flowToFunctor X) (flowToFunctor Y). -/
def flowHomToNatTrans {M : MonoidStruct} {C : SmallCat} {X Y : MonoidFlow M C}
    (φ : FlowHom X Y) : NatTrans (flowToFunctor X) (flowToFunctor Y) where
  app _ := φ.hom
  naturality g := φ.equivariant g

/-- Canonical morphism map NatTrans F G -> FlowHom (functorToFlow F) (functorToFlow G). -/
def natTransToFlowHom {M : MonoidStruct} {C : SmallCat} {F G : CatFunctor (deloopingCat M) C}
    (α : NatTrans F G) : FlowHom (functorToFlow F) (functorToFlow G) where
  hom := α.app PUnit.unit
  equivariant g := α.naturality g

/-- Concrete additive monoid (Nat, +, 0) of discrete time steps. -/
def natAddMonoid : MonoidStruct where
  Carrier := Nat
  mul := Nat.add
  one := 0
  mul_assoc := Nat.add_assoc
  one_mul := Nat.zero_add
  mul_one := Nat.add_zero

/-- Concrete discrete dynamical system (Nat-flow in Set) generated by iterating step : A -> A. -/
def iterFlow (A : Type) (step : A → A) : MonoidFlow natAddMonoid setCat where
  obj := A
  act n := Nat.rec (motive := fun _ => A → A) (fun x => x) (fun _ f x => step (f x)) n
  act_one := rfl
  act_mul g h := by
    induction h with
    | zero => rfl
    | succ h ih =>
      funext x
      exact congrArg step (congrFun ih x)

/-- Concrete 2-cycle discrete dynamical system on Bool generated by Boolean negation. -/
def boolNotFlow : MonoidFlow natAddMonoid setCat :=
  iterFlow Bool not

/-- Main theorem for MathOverflow 171438:
    1. Strict isomorphism of categories between M-flows over C and Func(BM, C):
       object-level round-trip identities, morphism-level round-trip identities,
       and strict preservation of identities and composition.
    2. Concrete discrete dynamical systems theorem for (Nat, +, 0)-flows in Set:
       any two Nat-flows on the same carrier with the same generator act 1 are equal,
       and iterFlow A step has generator step.
    3. Concrete positive and negative equivariance witnesses on boolNotFlow:
       not is an equivariant endomorphism of boolNotFlow, whereas the constant map
       (fun _ => false) is not equivariant. -/
theorem main :
    (∀ (M : MonoidStruct) (C : SmallCat),
      (∀ X : MonoidFlow M C, functorToFlow (flowToFunctor X) = X) ∧
      (∀ F : CatFunctor (deloopingCat M) C, flowToFunctor (functorToFlow F) = F) ∧
      (∀ (X : MonoidFlow M C),
        flowHomToNatTrans (FlowHom.id X) = NatTrans.id (flowToFunctor X)) ∧
      (∀ {X Y Z : MonoidFlow M C} (φ : FlowHom X Y) (ψ : FlowHom Y Z),
        flowHomToNatTrans (FlowHom.comp φ ψ) =
        NatTrans.vcomp (flowHomToNatTrans φ) (flowHomToNatTrans ψ)) ∧
      (∀ {X Y : MonoidFlow M C} (φ : FlowHom X Y),
        natTransToFlowHom (flowHomToNatTrans φ) = φ) ∧
      (∀ {F G : CatFunctor (deloopingCat M) C} (α : NatTrans F G),
        HEq (flowHomToNatTrans (natTransToFlowHom α)) α)) ∧
    (∀ (A : Type) (step : A → A),
      (iterFlow A step).act (1 : Nat) = step ∧
      ∀ (X : MonoidFlow natAddMonoid setCat),
        X.obj = A → HEq (X.act (1 : Nat)) step → X = iterFlow A step) ∧
    ((∃ φ : FlowHom boolNotFlow boolNotFlow, φ.hom = not) ∧
     (¬ ∃ φ : FlowHom boolNotFlow boolNotFlow, φ.hom = fun _ => false)) := by
  sorry

end OMA.S_mo_171438
