import Mathlib.Logic.Basic

/-!
# MO-267808: Colimits of Small Categories in the Category of Big Categories

Let `Cat^{big}(ω)` be the category of (possibly large, locally small) categories
admitting small `ω`-filtered (directed) colimits with morphisms the functors
preserving small `ω`-filtered colimits, and let `Cat(ω) ⊂ Cat^{big}(ω)` be the
full subcategory of essentially small categories.

We formalize the complete negative answer and its set-theoretic contrast:

1. **Directed system of finite categories in `Cat(ω)`**: For each `n : Nat`, the
   finite category `FinSetLe n` of sets of cardinality `≤ n` is `u`-small and
   admits all `u`-small directed colimits; moreover, every functor out of
   `FinSetLe n` (in particular the transition inclusions `FinSetLe n ↪ FinSetLe m`
   and `FinSetLe n ↪ SetCat`) preserves all `u`-small directed colimits.
2. **Colimit in `Cat^{big}(ω)` is `Set`**: `SetCat` (the large category of
   `u`-small types) admits all `u`-small directed colimits and is the colimit of
   the `ω`-filtered diagram `(FinSetLe n)_{n ∈ ℕ}` in `Cat^{big}(ω)`: every
   compatible cocone of functors `F_n : FinSetLe n → E` (each automatically
   preserving directed colimits by Part 1) into a large category `E` with
   `u`-small directed colimits extends to a directed-colimit-preserving functor
   `G : SetCat → E`, unique up to natural isomorphism.
3. **`Set` is not essentially small**: By Cantor diagonalization, `SetCat` is
   not essentially `u`-small. Hence the `ω`-filtered colimit of the small
   categories `FinSetLe n` in `Cat^{big}(ω)` fails to lie in `Cat(ω)`, refuting
   that `Cat(ω) ⊂ Cat^{big}(ω)` preserves `ω`-filtered colimits.
4. **Positive contrast in `Cat` (without colimit preservation)**: By contrast,
   the inclusion `Cat^{small} ⊂ Cat^{big}` of `u`-small categories into large
   locally small categories (with arbitrary functors) preserves all `u`-small
   directed colimits, constructed directly as a `u`-small category.
-/

namespace OMA.S_mo_267808

universe u v w w₁ w₂ w₃

-- ============================================================================
-- 1. Categories, Functors, Natural Isomorphisms, and Essential Smallness
-- ============================================================================

structure Cat (Obj : Type u) where
  Hom : Obj → Obj → Type v
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f

structure Functor {Obj₁ : Type w₁} {Obj₂ : Type w₂}
    (C : Cat.{w₁, w} Obj₁) (D : Cat.{w₂, w} Obj₂) where
  obj : Obj₁ → Obj₂
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

def functorComp {Obj₁ : Type w₁} {Obj₂ : Type w₂} {Obj₃ : Type w₃}
    {C : Cat.{w₁, w} Obj₁} {D : Cat.{w₂, w} Obj₂} {E : Cat.{w₃, w} Obj₃}
    (G : Functor D E) (F : Functor C D) : Functor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]

structure Iso {Obj : Type v} (C : Cat.{v, u} Obj) (X Y : Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id Y
  inv_hom : C.comp inv hom = C.id X

structure NatIso {Obj₁ : Type w₁} {Obj₂ : Type w₂}
    {C : Cat.{w₁, w} Obj₁} {D : Cat.{w₂, w} Obj₂} (F G : Functor C D) where
  app : ∀ X, Iso D (F.obj X) (G.obj X)
  naturality : ∀ {X Y} (f : C.Hom X Y),
    D.comp (app Y).hom (F.map f) = D.comp (G.map f) (app X).hom

/-- A category `C` is essentially `u`-small if a `u`-small family hits every isomorphism class. -/
def IsEssSmall {Obj : Type v} (C : Cat.{v, u} Obj) : Prop :=
  ∃ (A : Type u) (f : A → Obj), ∀ X : Obj, ∃ a : A, Nonempty (Iso C (f a) X)

-- ============================================================================
-- 2. Directed Posets, `ω`-Filtered Colimits, and Preservation
-- ============================================================================

structure DirPoset where
  Idx : Type u
  le : Idx → Idx → Prop
  nonempty : Nonempty Idx
  refl : ∀ i, le i i
  trans : ∀ {i j k}, le i j → le j k → le i k
  directed : ∀ i j, ∃ k, le i k ∧ le j k

structure DirDiag {Obj : Type v} (C : Cat.{v, u} Obj) (I : DirPoset.{u}) where
  obj : I.Idx → Obj
  map : ∀ {i j}, I.le i j → C.Hom (obj i) (obj j)
  map_refl : ∀ i, map (I.refl i) = C.id (obj i)
  map_trans : ∀ {i j k} (hij : I.le i j) (hjk : I.le j k),
    map (I.trans hij hjk) = C.comp (map hjk) (map hij)

structure DirCocone {Obj : Type v} (C : Cat.{v, u} Obj) {I : DirPoset.{u}}
    (D : DirDiag C I) where
  pt : Obj
  ι : ∀ i, C.Hom (D.obj i) pt
  comm : ∀ {i j} (h : I.le i j), C.comp (ι j) (D.map h) = ι i

def IsDirColim {Obj : Type v} (C : Cat.{v, u} Obj) {I : DirPoset.{u}}
    {D : DirDiag C I} (c : DirCocone C D) : Prop :=
  ∀ (c' : DirCocone C D),
    ∃ (u : C.Hom c.pt c'.pt),
      (∀ i, C.comp u (c.ι i) = c'.ι i) ∧
      (∀ (u' : C.Hom c.pt c'.pt), (∀ i, C.comp u' (c.ι i) = c'.ι i) → u' = u)

def HasDirColims {Obj : Type v} (C : Cat.{v, u} Obj) : Prop :=
  ∀ (I : DirPoset.{u}) (D : DirDiag C I), ∃ c : DirCocone C D, IsDirColim C c

def mapDirDiag {Obj₁ : Type w₁} {Obj₂ : Type w₂} {C : Cat.{w₁, u} Obj₁} {D : Cat.{w₂, u} Obj₂}
    (F : Functor C D) {I : DirPoset.{u}} (X : DirDiag C I) : DirDiag D I where
  obj := fun i => F.obj (X.obj i)
  map := fun h => F.map (X.map h)
  map_refl := fun i => by rw [X.map_refl, F.map_id]
  map_trans := fun hij hjk => by rw [X.map_trans, F.map_comp]

def mapDirCocone {Obj₁ : Type w₁} {Obj₂ : Type w₂} {C : Cat.{w₁, u} Obj₁} {D : Cat.{w₂, u} Obj₂}
    (F : Functor C D) {I : DirPoset.{u}} {X : DirDiag C I} (c : DirCocone C X) :
    DirCocone D (mapDirDiag F X) where
  pt := F.obj c.pt
  ι := fun i => F.map (c.ι i)
  comm := fun h => by dsimp only [mapDirDiag]; rw [← F.map_comp, c.comm h]

def PreservesDirColims {Obj₁ : Type w₁} {Obj₂ : Type w₂}
    {C : Cat.{w₁, u} Obj₁} {D : Cat.{w₂, u} Obj₂} (F : Functor C D) : Prop :=
  ∀ (I : DirPoset.{u}) (X : DirDiag C I) (c : DirCocone C X),
    IsDirColim C c → IsDirColim D (mapDirCocone F c)

-- ============================================================================
-- 3. `SetCat` and the Directed System `FinSetLe n`
-- ============================================================================

abbrev SetCat : Cat.{u + 1, u} (Type u) where
  Hom := fun X Y => X → Y
  id := fun _ x => x
  comp := fun g f x => g (f x)
  comp_assoc := fun _ _ _ => rfl
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl

abbrev FinObj (n : Nat) : Type u := ULift.{u} { m : Nat // m ≤ n }

abbrev FinSetLe (n : Nat) : Cat.{u, u} (FinObj.{u} n) where
  Hom := fun a b => ULift.{u} (Fin a.down.val → Fin b.down.val)
  id := fun _ => ULift.up (fun x => x)
  comp := fun g f => ULift.up (fun x => g.down (f.down x))
  comp_assoc := fun _ _ _ => rfl
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl

def finSetLeIncl {n m : Nat} (h : n ≤ m) : Functor (FinSetLe.{u} n) (FinSetLe.{u} m) where
  obj := fun a => ULift.up ⟨a.down.val, Nat.le_trans a.down.property h⟩
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def finSetLeToSet (n : Nat) : Functor (FinSetLe.{u} n) SetCat.{u} where
  obj := fun a => ULift.{u} (Fin a.down.val)
  map := fun f x => ULift.up (f.down x.down)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def CoconeNatIso {ObjE : Type (u + 1)} (E : Cat.{u + 1, u} ObjE)
    (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
    (hFcompat : ∀ (n m : Nat) (h : n ≤ m), functorComp (F m) (finSetLeIncl.{u} h) = F n)
    (G : Functor SetCat.{u} E) : Prop :=
  ∃ (α : ∀ n : Nat, NatIso (functorComp G (finSetLeToSet.{u} n)) (F n)),
    ∀ (n m : Nat) (h : n ≤ m) (X : FinObj.{u} n),
      (congrFun (congrArg Functor.obj (hFcompat n m h)) X ▸
        ((α m).app ((finSetLeIncl.{u} h).obj X)).hom) =
      ((α n).app X).hom

-- ============================================================================
-- 4. Directed Systems of Small Categories (for Part 4 Contrast)
-- ============================================================================

structure SmallCatDirSys (I : DirPoset.{u}) where
  Obj : I.Idx → Type u
  cat : ∀ i, Cat.{u, u} (Obj i)
  map : ∀ {i j}, I.le i j → Functor (cat i) (cat j)
  map_refl_obj : ∀ i X, (map (I.refl i)).obj X = X
  map_refl_map : ∀ i {X Y} (f : (cat i).Hom X Y),
    (map_refl_obj i Y) ▸ (map_refl_obj i X) ▸ (map (I.refl i)).map f = f
  map_trans_obj : ∀ {i j k} (hij : I.le i j) (hjk : I.le j k) X,
    (map (I.trans hij hjk)).obj X = (map hjk).obj ((map hij).obj X)
  map_trans_map : ∀ {i j k} (hij : I.le i j) (hjk : I.le j k) {X Y} (f : (cat i).Hom X Y),
    (map_trans_obj hij hjk Y) ▸ (map_trans_obj hij hjk X) ▸ (map (I.trans hij hjk)).map f =
      (map hjk).map ((map hij).map f)

-- ============================================================================
-- 5. Main Theorem (MO-267808)
-- ============================================================================

theorem main :
    -- Part 1: Each `FinSetLe n` is `u`-small, admits all `u`-small directed colimits,
    -- and every functor out of `FinSetLe n` (in particular `FinSetLe n ↪ FinSetLe m`
    -- and `FinSetLe n ↪ SetCat`) preserves all `u`-small directed colimits.
    ((∀ n : Nat, HasDirColims (FinSetLe.{u} n)) ∧
     (∀ (n m : Nat) (h : n ≤ m), PreservesDirColims (finSetLeIncl.{u} h)) ∧
     (∀ n : Nat, PreservesDirColims (finSetLeToSet.{u} n)) ∧
     (∀ (ObjE : Type (u + 1)) (E : Cat.{u + 1, u} ObjE) (n : Nat)
       (F : Functor (FinSetLe.{u} n) E), PreservesDirColims F)) ∧
    -- Part 2: `SetCat` admits all `u`-small directed colimits and is the colimit of
    -- `(FinSetLe n)_{n ∈ ℕ}` in `Cat^{big}(ω)`: every compatible cocone of functors
    -- `F_n : FinSetLe n → E` (each preserving directed colimits by Part 1) into a
    -- large locally small category `E` with `u`-small directed colimits extends to a
    -- directed-colimit-preserving functor `G : SetCat → E`, unique up to natural iso.
    (HasDirColims SetCat.{u} ∧
     (∀ (ObjE : Type (u + 1)) (E : Cat.{u + 1, u} ObjE) (_hE : HasDirColims E)
       (F : ∀ n : Nat, Functor (FinSetLe.{u} n) E)
       (_hFcompat : ∀ (n m : Nat) (h : n ≤ m),
         functorComp (F m) (finSetLeIncl.{u} h) = F n),
       (∃ (G : Functor SetCat.{u} E),
         PreservesDirColims G ∧
         CoconeNatIso E F _hFcompat G) ∧
       (∀ (G₁ G₂ : Functor SetCat.{u} E),
         PreservesDirColims G₁ → PreservesDirColims G₂ →
         CoconeNatIso E F _hFcompat G₁ →
         CoconeNatIso E F _hFcompat G₂ →
         Nonempty (NatIso G₁ G₂)))) ∧
    -- Part 3: `SetCat` is NOT essentially `u`-small, so the `ω`-filtered colimit of
    -- small categories `(FinSetLe n)` in `Cat^{big}(ω)` does not lie in `Cat(ω)`.
    (¬ IsEssSmall SetCat.{u}) ∧
    -- Part 4: Positive contrast — in `Cat` (arbitrary functors, without requiring
    -- preservation of `ω`-filtered colimits), every `u`-small directed system of
    -- `u`-small categories has a `u`-small colimit that remains a colimit in `Cat^{big}`.
    (∀ (I : DirPoset.{u}) (D : SmallCatDirSys.{u} I),
      ∃ (ObjC : Type u) (C : Cat.{u, u} ObjC)
        (ι : ∀ i : I.Idx, Functor (D.cat i) C),
        (∀ {i j} (h : I.le i j), functorComp (ι j) (D.map h) = ι i) ∧
        (∀ (ObjE : Type (u + 1)) (E : Cat.{u + 1, u} ObjE)
          (F : ∀ i : I.Idx, Functor (D.cat i) E)
          (_hF : ∀ {i j} (h : I.le i j), functorComp (F j) (D.map h) = F i),
          ∃ (G : Functor C E),
            (∀ i, functorComp G (ι i) = F i) ∧
            (∀ (G' : Functor C E), (∀ i, functorComp G' (ι i) = F i) → G' = G))) := by
  sorry

end OMA.S_mo_267808
