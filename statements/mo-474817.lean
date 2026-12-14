/-
Copyright 2026 Open Math Agents.
Formalization of MathOverflow 474817:
Monomorphisms ((-1)-truncated maps) are preserved by 0-truncation
in the 1-groupoid model of 1-types (following the HoTT internal-language proof
using HoTT Book 4.6.1 and 7.3.12).
Source: https://mathoverflow.net/questions/474817
-/

import Mathlib.Init

namespace OMA.S_mo_474817

/-- Concrete small groupoid (1-truncated space / 1-type). -/
structure Groupoid where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ a : Obj, Hom a a
  comp : ∀ {a b c : Obj}, Hom a b → Hom b c → Hom a c
  inv : ∀ {a b : Obj}, Hom a b → Hom b a
  id_comp : ∀ {a b : Obj} (f : Hom a b), comp (id a) f = f
  comp_id : ∀ {a b : Obj} (f : Hom a b), comp f (id b) = f
  comp_assoc : ∀ {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp (comp f g) h = comp f (comp g h)
  inv_comp : ∀ {a b : Obj} (f : Hom a b), comp (inv f) f = id b
  comp_inv : ∀ {a b : Obj} (f : Hom a b), comp f (inv f) = id a

/-- Concrete functor between groupoids. -/
structure GpdFunctor (X Y : Groupoid) where
  obj : X.Obj → Y.Obj
  map : ∀ {a b : X.Obj}, X.Hom a b → Y.Hom (obj a) (obj b)
  map_id : ∀ a : X.Obj, map (X.id a) = Y.id (obj a)
  map_comp : ∀ {a b c : X.Obj} (f : X.Hom a b) (g : X.Hom b c),
    map (X.comp f g) = Y.comp (map f) (map g)

/-- Composition of groupoid functors. -/
def GpdFunctor.comp {X Y Z : Groupoid} (F : GpdFunctor X Y) (G : GpdFunctor Y Z) :
    GpdFunctor X Z where
  obj x := G.obj (F.obj x)
  map f := G.map (F.map f)
  map_id a := by rw [F.map_id, G.map_id]
  map_comp f g := by rw [F.map_comp, G.map_comp]

/-- Point of the homotopy fiber of F : X -> Y over y : Y.Obj. -/
structure HomotopyFiber {X Y : Groupoid} (F : GpdFunctor X Y) (y : Y.Obj) where
  src : X.Obj
  path : Y.Hom (F.obj src) y

/-- Morphism in the homotopy fiber of F over y. -/
structure FiberHom {X Y : Groupoid} {F : GpdFunctor X Y} {y : Y.Obj}
    (p q : HomotopyFiber F y) where
  hom : X.Hom p.src q.src
  comm : Y.comp (F.map hom) q.path = p.path

/-- A functor F : X -> Y is a monomorphism ((-1)-truncated) if every homotopy fiber
    is empty or contractible, i.e. any two points in the same fiber are connected by
    a unique fiber morphism. -/
def IsMono {X Y : Groupoid} (F : GpdFunctor X Y) : Prop :=
  ∀ (y : Y.Obj) (p q : HomotopyFiber F y),
    ∃ u : FiberHom p q, ∀ v : FiberHom p q, v = u

/-- A functor F : X -> Y is an embedding (HoTT Book 4.6.1 / fully faithful) if the
    induced action on path spaces F.map : X.Hom a b -> Y.Hom (F.obj a) (F.obj b)
    is bijective (contractible fibers) for all a, b. -/
def IsEmbedding {X Y : Groupoid} (F : GpdFunctor X Y) : Prop :=
  ∀ (a b : X.Obj) (g : Y.Hom (F.obj a) (F.obj b)),
    ∃ f : X.Hom a b, F.map f = g ∧ ∀ f' : X.Hom a b, F.map f' = g → f' = f

/-- Connected-component equivalence relation (propositional truncation of path spaces). -/
def pi0Setoid (X : Groupoid) : Setoid X.Obj where
  r a b := Nonempty (X.Hom a b)
  iseqv :=
    { refl := fun a => ⟨X.id a⟩
      symm := fun ⟨f⟩ => ⟨X.inv f⟩
      trans := fun ⟨f⟩ ⟨g⟩ => ⟨X.comp f g⟩ }

/-- Set of connected components pi_0(X) = ||X||_0. -/
def pi0 (X : Groupoid) : Type :=
  Quotient (pi0Setoid X)

/-- Canonical projection |a|_0 : pi_0(X). -/
def pi0Mk (X : Groupoid) (a : X.Obj) : pi0 X :=
  Quotient.mk (pi0Setoid X) a

/-- Functorial action ||F||_0 : pi_0(X) -> pi_0(Y). -/
def pi0Map {X Y : Groupoid} (F : GpdFunctor X Y) : pi0 X → pi0 Y :=
  Quotient.lift (fun a => pi0Mk Y (F.obj a)) (fun _ _ ⟨f⟩ => Quotient.sound ⟨F.map f⟩)

/-- Inclusion of a set (0-type) A as a discrete (0-truncated) groupoid. -/
def discreteGpd (A : Type) : Groupoid where
  Obj := A
  Hom a b := PLift (a = b)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩
  inv f := ⟨f.down.symm⟩
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  comp_assoc f g h := by cases f; cases g; cases h; rfl
  inv_comp f := by cases f with | up h => cases h; rfl
  comp_inv f := by cases f with | up h => cases h; rfl

/-- 0-truncation of a groupoid X, included back into Groupoid: tau_{<= 0}(X). -/
def tau0Obj (X : Groupoid) : Groupoid :=
  discreteGpd (pi0 X)

/-- Unit functor eta_X : X -> tau_{<= 0}(X) of the 0-truncation adjunction. -/
def tau0Unit (X : Groupoid) : GpdFunctor X (tau0Obj X) where
  obj := pi0Mk X
  map f := ⟨Quotient.sound ⟨f⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Action of the 0-truncation functor on morphisms: tau_{<= 0}(F) : tau_{<= 0}(X) -> tau_{<= 0}(Y). -/
def tau0Map {X Y : Groupoid} (F : GpdFunctor X Y) : GpdFunctor (tau0Obj X) (tau0Obj Y) where
  obj := pi0Map F
  map f := ⟨congrArg (pi0Map F) f.down⟩
  map_id _ := rfl
  map_comp f g := by cases f; cases g; rfl

/-- Concrete terminal (contractible) groupoid 1. -/
def unitGpd : Groupoid where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  inv _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl

/-- Concrete classifying groupoid B(Z/2Z) with one object and automorphism group Z/2Z. -/
def bz2Gpd : Groupoid where
  Obj := Unit
  Hom _ _ := Bool
  id _ := false
  comp a b := xor a b
  inv a := a
  id_comp a := by cases a <;> rfl
  comp_id a := by cases a <;> rfl
  comp_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  inv_comp a := by cases a <;> rfl
  comp_inv a := by cases a <;> rfl

/-- Concrete coproduct groupoid B(Z/2Z) + 1 with two components:
    false has automorphism group Z/2Z, true has trivial automorphism group. -/
def bz2PlusUnitGpd : Groupoid where
  Obj := Bool
  Hom a b :=
    match a, b with
    | false, false => Bool
    | true, true => Unit
    | _, _ => Empty
  id a :=
    match a with
    | false => false
    | true => ()
  comp {a b c} f g :=
    match a, b, c, f, g with
    | false, false, false, f, g => xor f g
    | true, true, true, (), () => ()
  inv {a b} f :=
    match a, b, f with
    | false, false, f => f
    | true, true, () => ()
  id_comp {a b} f := by
    cases a <;> cases b
    · cases f <;> rfl
    · cases f
    · cases f
    · cases f; rfl
  comp_id {a b} f := by
    cases a <;> cases b
    · cases f <;> rfl
    · cases f
    · cases f
    · cases f; rfl
  comp_assoc {a b c d} f g h := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> cases g <;> cases h <;> rfl
  inv_comp {a b} f := by
    cases a <;> cases b
    · cases f <;> rfl
    · cases f
    · cases f
    · cases f; rfl
  comp_inv {a b} f := by
    cases a <;> cases b
    · cases f <;> rfl
    · cases f
    · cases f
    · cases f; rfl

/-- Positive witness: inclusion B(Z/2Z) -> B(Z/2Z) + 1 of the first connected component. -/
def bz2InlFunctor : GpdFunctor bz2Gpd bz2PlusUnitGpd where
  obj _ := false
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Boundary counterexample: basepoint inclusion 1 -> B(Z/2Z).
    Its 0-truncation is a monomorphism (isomorphism on pi_0), yet it is not a monomorphism. -/
def ptToBZ2Functor : GpdFunctor unitGpd bz2Gpd where
  obj _ := ()
  map _ := false
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Main theorem for MathOverflow 474817:
    1. HoTT Book 4.6.1 equivalence: a morphism of groupoids is a monomorphism
       ((-1)-truncated homotopy fibers) iff it is an embedding (ap_F has an inverse).
    2. HoTT Book 7.3.12 path characterization of 0-truncation:
       |a|_0 = |b|_0 in pi_0(X) iff ||Hom_X(a, b)||_{-1}.
    3. Left-adjoint universal property of 0-truncation tau_{<= 0}:
       every functor X -> discreteGpd A factors uniquely through tau0Unit X.
    4. Main affirmative answer: if F : X -> Y is a monomorphism, then pi0Map F is injective
       and tau0Map F : tau_{<= 0}(X) -> tau_{<= 0}(Y) is again a monomorphism.
    5. Concrete witnesses: bz2InlFunctor : B(Z/2Z) -> B(Z/2Z) + 1 is a monomorphism
       preserved by tau_{<= 0}, whereas ptToBZ2Functor : 1 -> B(Z/2Z) is not a monomorphism
       even though tau0Map ptToBZ2Functor is a monomorphism. -/
theorem main :
    (∀ (X Y : Groupoid) (F : GpdFunctor X Y), IsMono F ↔ IsEmbedding F) ∧
    (∀ (X : Groupoid) (a b : X.Obj), pi0Mk X a = pi0Mk X b ↔ Nonempty (X.Hom a b)) ∧
    (∀ (X : Groupoid) (A : Type) (G : GpdFunctor X (discreteGpd A)),
      ∃ H : GpdFunctor (tau0Obj X) (discreteGpd A),
        GpdFunctor.comp (tau0Unit X) H = G ∧
        ∀ H' : GpdFunctor (tau0Obj X) (discreteGpd A),
          GpdFunctor.comp (tau0Unit X) H' = G → H' = H) ∧
    (∀ (X Y : Groupoid) (F : GpdFunctor X Y),
      IsMono F →
      (∀ x y : pi0 X, pi0Map F x = pi0Map F y → x = y) ∧
      IsMono (tau0Map F)) ∧
    (IsMono bz2InlFunctor ∧ IsMono (tau0Map bz2InlFunctor) ∧
     ¬ IsMono ptToBZ2Functor ∧ IsMono (tau0Map ptToBZ2Functor)) := by
  sorry

end OMA.S_mo_474817
