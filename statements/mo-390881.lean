import Mathlib.Logic.Basic

namespace OMA.S_mo_390881

/-!
# Different levels of isomorphism, equivalence, and adjunction between bicategories

Formalization of MathOverflow 390881:
Given two bicategories `B` and `C`, there are 22 naive notions of sameness:
- 1 notion of equality (`B = C`),
- 3 notions of isomorphism (`IsoRel fl` for `fl ∈ {strict, pseudo, lax}`),
- 9 notions of biequivalence (`EquivRel fFl tFl` for functor flavor `fFl` and
  transformation flavor `tFl`),
- 9 notions of biadjunction (`AdjRel fFl tFl` for functor flavor `fFl` and
  transformation flavor `tFl`).

The main theorem establishes:
1. All 6 collapses (degeneracies), reducing 22 naive notions to 16:
   - Lax isomorphisms collapse to pseudo-isomorphisms.
   - Lax transformations in a biequivalence collapse to pseudonatural transformations.
   - Lax functors in a biequivalence collapse to pseudofunctors.
2. The complete implication hierarchy (preorder) among all 22 notions.
3. Strict separations and incomparabilities across the collapsed hierarchy,
   including the incomparability of fully strict 2-adjunctions and fully lax
   biequivalences, the incomparability of `(strict, pseudo)` and `(pseudo, strict)`
   biequivalences, and the non-collapse of both lax transformations and lax functors
   at the biadjunction level.
-/

/-- A bicategory (with small objects, 1-cells, and 2-cells). -/
structure Bicategory where
  Obj : Type
  Hom : Obj → Obj → Type
  TwoCell : {X Y : Obj} → Hom X Y → Hom X Y → Type
  id1 : (X : Obj) → Hom X X
  comp1 : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id2 : {X Y : Obj} → (f : Hom X Y) → TwoCell f f
  vcomp : {X Y : Obj} → {f g h : Hom X Y} → TwoCell g h → TwoCell f g → TwoCell f h
  hcomp : {X Y Z : Obj} → {g g' : Hom Y Z} → {f f' : Hom X Y} →
    TwoCell g g' → TwoCell f f' → TwoCell (comp1 g f) (comp1 g' f')
  vcomp_id_left : ∀ {X Y : Obj} {f g : Hom X Y} (α : TwoCell f g), vcomp (id2 g) α = α
  vcomp_id_right : ∀ {X Y : Obj} {f g : Hom X Y} (α : TwoCell f g), vcomp α (id2 f) = α
  vcomp_assoc : ∀ {X Y : Obj} {f g h k : Hom X Y}
    (γ : TwoCell h k) (β : TwoCell g h) (α : TwoCell f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  hcomp_id : ∀ {X Y Z : Obj} (g : Hom Y Z) (f : Hom X Y),
    hcomp (id2 g) (id2 f) = id2 (comp1 g f)
  interchange : ∀ {X Y Z : Obj} {g1 g2 g3 : Hom Y Z} {f1 f2 f3 : Hom X Y}
    (β2 : TwoCell g2 g3) (β1 : TwoCell g1 g2) (α2 : TwoCell f2 f3) (α1 : TwoCell f1 f2),
    vcomp (hcomp β2 α2) (hcomp β1 α1) = hcomp (vcomp β2 β1) (vcomp α2 α1)
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    TwoCell (comp1 (comp1 h g) f) (comp1 h (comp1 g f))
  assocInv : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    TwoCell (comp1 h (comp1 g f)) (comp1 (comp1 h g) f)
  assoc_inv_left : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    vcomp (assocInv h g f) (assoc h g f) = id2 (comp1 (comp1 h g) f)
  assoc_inv_right : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    vcomp (assoc h g f) (assocInv h g f) = id2 (comp1 h (comp1 g f))
  assoc_nat : ∀ {W X Y Z : Obj} {h h' : Hom Y Z} {g g' : Hom X Y} {f f' : Hom W X}
    (γ : TwoCell h h') (β : TwoCell g g') (α : TwoCell f f'),
    vcomp (assoc h' g' f') (hcomp (hcomp γ β) α) =
      vcomp (hcomp γ (hcomp β α)) (assoc h g f)
  leftUnitor : ∀ {X Y : Obj} (f : Hom X Y), TwoCell (comp1 (id1 Y) f) f
  leftUnitorInv : ∀ {X Y : Obj} (f : Hom X Y), TwoCell f (comp1 (id1 Y) f)
  leftUnitor_inv_left : ∀ {X Y : Obj} (f : Hom X Y),
    vcomp (leftUnitorInv f) (leftUnitor f) = id2 (comp1 (id1 Y) f)
  leftUnitor_inv_right : ∀ {X Y : Obj} (f : Hom X Y),
    vcomp (leftUnitor f) (leftUnitorInv f) = id2 f
  leftUnitor_nat : ∀ {X Y : Obj} {f g : Hom X Y} (α : TwoCell f g),
    vcomp (leftUnitor g) (hcomp (id2 (id1 Y)) α) = vcomp α (leftUnitor f)
  rightUnitor : ∀ {X Y : Obj} (f : Hom X Y), TwoCell (comp1 f (id1 X)) f
  rightUnitorInv : ∀ {X Y : Obj} (f : Hom X Y), TwoCell f (comp1 f (id1 X))
  rightUnitor_inv_left : ∀ {X Y : Obj} (f : Hom X Y),
    vcomp (rightUnitorInv f) (rightUnitor f) = id2 (comp1 f (id1 X))
  rightUnitor_inv_right : ∀ {X Y : Obj} (f : Hom X Y),
    vcomp (rightUnitor f) (rightUnitorInv f) = id2 f
  rightUnitor_nat : ∀ {X Y : Obj} {f g : Hom X Y} (α : TwoCell f g),
    vcomp (rightUnitor g) (hcomp α (id2 (id1 X))) = vcomp α (rightUnitor f)
  pentagon : ∀ {V W X Y Z : Obj}
    (k : Hom Y Z) (h : Hom X Y) (g : Hom W X) (f : Hom V W),
    vcomp (hcomp (id2 k) (assoc h g f))
      (vcomp (assoc k (comp1 h g) f) (hcomp (assoc k h g) (id2 f))) =
      vcomp (assoc k h (comp1 g f)) (assoc (comp1 k h) g f)
  triangle : ∀ {X Y Z : Obj} (g : Hom Y Z) (f : Hom X Y),
    vcomp (hcomp (id2 g) (leftUnitor f)) (assoc g (id1 Y) f) =
      hcomp (rightUnitor g) (id2 f)

/-- Transport an equality of 1-cells to a 2-cell. -/
def eqToTwoCell {B : Bicategory} {X Y : B.Obj} {f g : B.Hom X Y} (h : f = g) :
    B.TwoCell f g :=
  h ▸ B.id2 f

/-- Invertibility of a 2-cell in a bicategory. -/
def TwoCell.IsIso {B : Bicategory} {X Y : B.Obj} {f g : B.Hom X Y}
    (α : B.TwoCell f g) : Prop :=
  ∃ β : B.TwoCell g f, B.vcomp β α = B.id2 f ∧ B.vcomp α β = B.id2 g

/-- A bicategory is strictly unital if composition with identity 1-cells is strict. -/
def Bicategory.IsStrictlyUnital (B : Bicategory) : Prop :=
  (∀ {X Y : B.Obj} (f : B.Hom X Y),
    ∃ h : B.comp1 (B.id1 Y) f = f, B.leftUnitor f = eqToTwoCell h) ∧
  (∀ {X Y : B.Obj} (f : B.Hom X Y),
    ∃ h : B.comp1 f (B.id1 X) = f, B.rightUnitor f = eqToTwoCell h)

/-- The three strictness flavors for functors and transformations between bicategories. -/
inductive Flavor
  | strict
  | pseudo
  | lax
  deriving DecidableEq

/-- Ordering on flavors: `strict ≤ pseudo ≤ lax`. -/
def Flavor.le : Flavor → Flavor → Prop
  | .strict, _ => True
  | .pseudo, .pseudo => True
  | .pseudo, .lax => True
  | .lax, .lax => True
  | _, _ => False

/-- A lax functor between bicategories. -/
structure LaxFunctor (B C : Bicategory) where
  obj : B.Obj → C.Obj
  map1 : {X Y : B.Obj} → B.Hom X Y → C.Hom (obj X) (obj Y)
  map2 : {X Y : B.Obj} → {f g : B.Hom X Y} → B.TwoCell f g → C.TwoCell (map1 f) (map1 g)
  comp : {X Y Z : B.Obj} → (g : B.Hom Y Z) → (f : B.Hom X Y) →
    C.TwoCell (C.comp1 (map1 g) (map1 f)) (map1 (B.comp1 g f))
  id : (X : B.Obj) → C.TwoCell (C.id1 (obj X)) (map1 (B.id1 X))
  map2_id : ∀ {X Y : B.Obj} (f : B.Hom X Y), map2 (B.id2 f) = C.id2 (map1 f)
  map2_vcomp : ∀ {X Y : B.Obj} {f g h : B.Hom X Y}
    (β : B.TwoCell g h) (α : B.TwoCell f g),
    map2 (B.vcomp β α) = C.vcomp (map2 β) (map2 α)
  comp_nat : ∀ {X Y Z : B.Obj} {g g' : B.Hom Y Z} {f f' : B.Hom X Y}
    (β : B.TwoCell g g') (α : B.TwoCell f f'),
    C.vcomp (map2 (B.hcomp β α)) (comp g f) =
      C.vcomp (comp g' f') (C.hcomp (map2 β) (map2 α))
  comp_assoc : ∀ {W X Y Z : B.Obj} (h : B.Hom Y Z) (g : B.Hom X Y) (f : B.Hom W X),
    C.vcomp (map2 (B.assoc h g f))
      (C.vcomp (comp (B.comp1 h g) f) (C.hcomp (comp h g) (C.id2 (map1 f)))) =
      C.vcomp (comp h (B.comp1 g f))
        (C.vcomp (C.hcomp (C.id2 (map1 h)) (comp g f))
          (C.assoc (map1 h) (map1 g) (map1 f)))
  comp_left_unit : ∀ {X Y : B.Obj} (f : B.Hom X Y),
    C.vcomp (map2 (B.leftUnitor f))
      (C.vcomp (comp (B.id1 Y) f) (C.hcomp (id Y) (C.id2 (map1 f)))) =
      C.leftUnitor (map1 f)
  comp_right_unit : ∀ {X Y : B.Obj} (f : B.Hom X Y),
    C.vcomp (map2 (B.rightUnitor f))
      (C.vcomp (comp f (B.id1 X)) (C.hcomp (C.id2 (map1 f)) (id X))) =
      C.rightUnitor (map1 f)

/-- A lax functor is strict if its compositors and unitors are identities along equalities. -/
def LaxFunctor.IsStrict {B C : Bicategory} (F : LaxFunctor B C) : Prop :=
  (∀ {X Y Z : B.Obj} (g : B.Hom Y Z) (f : B.Hom X Y),
    ∃ h : C.comp1 (F.map1 g) (F.map1 f) = F.map1 (B.comp1 g f), F.comp g f = eqToTwoCell h) ∧
  (∀ X : B.Obj, ∃ h : C.id1 (F.obj X) = F.map1 (B.id1 X), F.id X = eqToTwoCell h)

/-- A lax functor is a pseudofunctor if its compositors and unitors are invertible 2-cells. -/
def LaxFunctor.IsPseudo {B C : Bicategory} (F : LaxFunctor B C) : Prop :=
  (∀ {X Y Z : B.Obj} (g : B.Hom Y Z) (f : B.Hom X Y), TwoCell.IsIso (F.comp g f)) ∧
  (∀ X : B.Obj, TwoCell.IsIso (F.id X))

/-- Predicate asserting that a lax functor satisfies the given flavor. -/
def LaxFunctor.HasFlavor {B C : Bicategory} (fl : Flavor) (F : LaxFunctor B C) : Prop :=
  match fl with
  | .strict => F.IsStrict
  | .pseudo => F.IsPseudo
  | .lax => True

/-- The identity lax functor on a bicategory. -/
def idLax (B : Bicategory) : LaxFunctor B B where
  obj := fun X => X
  map1 := fun f => f
  map2 := fun α => α
  comp := fun g f => B.id2 (B.comp1 g f)
  id := fun X => B.id2 (B.id1 X)
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  comp_nat := fun β α => by rw [B.vcomp_id_right, B.vcomp_id_left]
  comp_assoc := fun h g f => by
    rw [B.hcomp_id, B.hcomp_id, B.vcomp_id_left, B.vcomp_id_right, B.vcomp_id_left,
      B.vcomp_id_left]
  comp_left_unit := fun f => by rw [B.hcomp_id, B.vcomp_id_left, B.vcomp_id_right]
  comp_right_unit := fun f => by rw [B.hcomp_id, B.vcomp_id_left, B.vcomp_id_right]

/-- Composition of lax functors. -/
def compLax {B C D : Bicategory} (G : LaxFunctor C D) (F : LaxFunctor B C) :
    LaxFunctor B D where
  obj := fun X => G.obj (F.obj X)
  map1 := fun f => G.map1 (F.map1 f)
  map2 := fun α => G.map2 (F.map2 α)
  comp := fun g f => D.vcomp (G.map2 (F.comp g f)) (G.comp (F.map1 g) (F.map1 f))
  id := fun X => D.vcomp (G.map2 (F.id X)) (G.id (F.obj X))
  map2_id := fun f => by rw [F.map2_id, G.map2_id]
  map2_vcomp := fun β α => by rw [F.map2_vcomp, G.map2_vcomp]
  comp_nat := fun β α => by
    rw [← D.vcomp_assoc, ← G.map2_vcomp, F.comp_nat, G.map2_vcomp, D.vcomp_assoc,
      G.comp_nat, ← D.vcomp_assoc]
  comp_assoc := fun h g f => by
    have hL :
        D.vcomp (G.map2 (F.map2 (B.assoc h g f)))
          (D.vcomp (D.vcomp (G.map2 (F.comp (B.comp1 h g) f))
              (G.comp (F.map1 (B.comp1 h g)) (F.map1 f)))
            (D.hcomp (D.vcomp (G.map2 (F.comp h g)) (G.comp (F.map1 h) (F.map1 g)))
              (D.id2 (G.map1 (F.map1 f))))) =
        D.vcomp (G.map2 (F.map2 (B.assoc h g f)))
          (D.vcomp (G.map2 (F.comp (B.comp1 h g) f))
            (D.vcomp (G.map2 (C.hcomp (F.comp h g) (C.id2 (F.map1 f))))
              (D.vcomp (G.comp (C.comp1 (F.map1 h) (F.map1 g)) (F.map1 f))
                (D.hcomp (G.comp (F.map1 h) (F.map1 g)) (D.id2 (G.map1 (F.map1 f))))))) := by
      calc
        D.vcomp (G.map2 (F.map2 (B.assoc h g f)))
            (D.vcomp (D.vcomp (G.map2 (F.comp (B.comp1 h g) f))
                (G.comp (F.map1 (B.comp1 h g)) (F.map1 f)))
              (D.hcomp (D.vcomp (G.map2 (F.comp h g)) (G.comp (F.map1 h) (F.map1 g)))
                (D.id2 (G.map1 (F.map1 f)))))
          = D.vcomp (G.map2 (F.map2 (B.assoc h g f)))
              (D.vcomp (G.map2 (F.comp (B.comp1 h g) f))
                (D.vcomp (G.comp (F.map1 (B.comp1 h g)) (F.map1 f))
                  (D.vcomp (D.hcomp (G.map2 (F.comp h g)) (D.id2 (G.map1 (F.map1 f))))
                    (D.hcomp (G.comp (F.map1 h) (F.map1 g)) (D.id2 (G.map1 (F.map1 f))))))) := by
            rw [D.interchange, D.vcomp_id_left, D.vcomp_assoc]
        _ = D.vcomp (G.map2 (F.map2 (B.assoc h g f)))
              (D.vcomp (G.map2 (F.comp (B.comp1 h g) f))
                (D.vcomp (D.vcomp (G.comp (F.map1 (B.comp1 h g)) (F.map1 f))
                    (D.hcomp (G.map2 (F.comp h g)) (G.map2 (C.id2 (F.map1 f)))))
                  (D.hcomp (G.comp (F.map1 h) (F.map1 g)) (D.id2 (G.map1 (F.map1 f)))))) := by
            rw [G.map2_id, D.vcomp_assoc]
        _ = D.vcomp (G.map2 (F.map2 (B.assoc h g f)))
              (D.vcomp (G.map2 (F.comp (B.comp1 h g) f))
                (D.vcomp (G.map2 (C.hcomp (F.comp h g) (C.id2 (F.map1 f))))
                  (D.vcomp (G.comp (C.comp1 (F.map1 h) (F.map1 g)) (F.map1 f))
                    (D.hcomp (G.comp (F.map1 h) (F.map1 g)) (D.id2 (G.map1 (F.map1 f))))))) := by
            rw [← G.comp_nat, D.vcomp_assoc]
    have hR :
        D.vcomp (D.vcomp (G.map2 (F.comp h (B.comp1 g f))) (G.comp (F.map1 h) (F.map1 (B.comp1 g f))))
          (D.vcomp
            (D.hcomp (D.id2 (G.map1 (F.map1 h)))
              (D.vcomp (G.map2 (F.comp g f)) (G.comp (F.map1 g) (F.map1 f))))
            (D.assoc (G.map1 (F.map1 h)) (G.map1 (F.map1 g)) (G.map1 (F.map1 f)))) =
        D.vcomp (G.map2 (F.comp h (B.comp1 g f)))
          (D.vcomp (G.map2 (C.hcomp (C.id2 (F.map1 h)) (F.comp g f)))
            (D.vcomp (G.comp (F.map1 h) (C.comp1 (F.map1 g) (F.map1 f)))
              (D.vcomp (D.hcomp (D.id2 (G.map1 (F.map1 h))) (G.comp (F.map1 g) (F.map1 f)))
                (D.assoc (G.map1 (F.map1 h)) (G.map1 (F.map1 g)) (G.map1 (F.map1 f)))))) := by
      calc
        D.vcomp (D.vcomp (G.map2 (F.comp h (B.comp1 g f))) (G.comp (F.map1 h) (F.map1 (B.comp1 g f))))
            (D.vcomp
              (D.hcomp (D.id2 (G.map1 (F.map1 h)))
                (D.vcomp (G.map2 (F.comp g f)) (G.comp (F.map1 g) (F.map1 f))))
              (D.assoc (G.map1 (F.map1 h)) (G.map1 (F.map1 g)) (G.map1 (F.map1 f))))
          = D.vcomp (G.map2 (F.comp h (B.comp1 g f)))
              (D.vcomp
                (D.vcomp (G.comp (F.map1 h) (F.map1 (B.comp1 g f)))
                  (D.hcomp (G.map2 (C.id2 (F.map1 h))) (G.map2 (F.comp g f))))
                (D.vcomp (D.hcomp (D.id2 (G.map1 (F.map1 h))) (G.comp (F.map1 g) (F.map1 f)))
                  (D.assoc (G.map1 (F.map1 h)) (G.map1 (F.map1 g)) (G.map1 (F.map1 f))))) := by
            rw [G.map2_id, D.vcomp_assoc, D.vcomp_assoc, ← D.vcomp_assoc (D.hcomp _ (G.map2 (F.comp g f))),
              D.interchange, D.vcomp_id_left]
        _ = D.vcomp (G.map2 (F.comp h (B.comp1 g f)))
              (D.vcomp (G.map2 (C.hcomp (C.id2 (F.map1 h)) (F.comp g f)))
                (D.vcomp (G.comp (F.map1 h) (C.comp1 (F.map1 g) (F.map1 f)))
                  (D.vcomp (D.hcomp (D.id2 (G.map1 (F.map1 h))) (G.comp (F.map1 g) (F.map1 f)))
                    (D.assoc (G.map1 (F.map1 h)) (G.map1 (F.map1 g)) (G.map1 (F.map1 f)))))) := by
            rw [← G.comp_nat, D.vcomp_assoc]
    rw [hL, hR, ← G.comp_assoc]
    calc
      D.vcomp (G.map2 (F.map2 (B.assoc h g f)))
          (D.vcomp (G.map2 (F.comp (B.comp1 h g) f))
            (D.vcomp (G.map2 (C.hcomp (F.comp h g) (C.id2 (F.map1 f))))
              (D.vcomp (G.comp (C.comp1 (F.map1 h) (F.map1 g)) (F.map1 f))
                (D.hcomp (G.comp (F.map1 h) (F.map1 g)) (D.id2 (G.map1 (F.map1 f)))))))
        = D.vcomp
            (G.map2 (C.vcomp (F.map2 (B.assoc h g f))
              (C.vcomp (F.comp (B.comp1 h g) f) (C.hcomp (F.comp h g) (C.id2 (F.map1 f))))))
            (D.vcomp (G.comp (C.comp1 (F.map1 h) (F.map1 g)) (F.map1 f))
              (D.hcomp (G.comp (F.map1 h) (F.map1 g)) (D.id2 (G.map1 (F.map1 f))))) := by
          rw [G.map2_vcomp, G.map2_vcomp, D.vcomp_assoc, D.vcomp_assoc]
      _ = D.vcomp
            (G.map2 (C.vcomp (F.comp h (B.comp1 g f))
              (C.vcomp (C.hcomp (C.id2 (F.map1 h)) (F.comp g f))
                (C.assoc (F.map1 h) (F.map1 g) (F.map1 f)))))
            (D.vcomp (G.comp (C.comp1 (F.map1 h) (F.map1 g)) (F.map1 f))
              (D.hcomp (G.comp (F.map1 h) (F.map1 g)) (D.id2 (G.map1 (F.map1 f))))) := by
          rw [F.comp_assoc]
      _ = D.vcomp (G.map2 (F.comp h (B.comp1 g f)))
            (D.vcomp (G.map2 (C.hcomp (C.id2 (F.map1 h)) (F.comp g f)))
              (D.vcomp (G.map2 (C.assoc (F.map1 h) (F.map1 g) (F.map1 f)))
                (D.vcomp (G.comp (C.comp1 (F.map1 h) (F.map1 g)) (F.map1 f))
                  (D.hcomp (G.comp (F.map1 h) (F.map1 g)) (D.id2 (G.map1 (F.map1 f))))))) := by
          rw [G.map2_vcomp, G.map2_vcomp, D.vcomp_assoc, D.vcomp_assoc]
  comp_left_unit := fun f => by
    calc
      D.vcomp (G.map2 (F.map2 (B.leftUnitor f)))
          (D.vcomp (D.vcomp (G.map2 (F.comp (B.id1 _) f)) (G.comp (F.map1 (B.id1 _)) (F.map1 f)))
            (D.hcomp (D.vcomp (G.map2 (F.id _)) (G.id (F.obj _))) (D.id2 (G.map1 (F.map1 f)))))
        = D.vcomp (G.map2 (F.map2 (B.leftUnitor f)))
            (D.vcomp (G.map2 (F.comp (B.id1 _) f))
              (D.vcomp
                (D.vcomp (G.comp (F.map1 (B.id1 _)) (F.map1 f))
                  (D.hcomp (G.map2 (F.id _)) (G.map2 (C.id2 (F.map1 f)))))
                (D.hcomp (G.id (F.obj _)) (D.id2 (G.map1 (F.map1 f)))))) := by
          rw [G.map2_id, D.vcomp_assoc, D.vcomp_assoc,
            D.interchange, D.vcomp_id_left]
      _ = D.vcomp
            (G.map2 (C.vcomp (F.map2 (B.leftUnitor f))
              (C.vcomp (F.comp (B.id1 _) f) (C.hcomp (F.id _) (C.id2 (F.map1 f))))))
            (D.vcomp (G.comp (C.id1 (F.obj _)) (F.map1 f))
              (D.hcomp (G.id (F.obj _)) (D.id2 (G.map1 (F.map1 f))))) := by
          rw [← G.comp_nat, G.map2_vcomp, G.map2_vcomp, D.vcomp_assoc, D.vcomp_assoc, D.vcomp_assoc]
      _ = D.leftUnitor (G.map1 (F.map1 f)) := by
          rw [F.comp_left_unit, G.comp_left_unit]
  comp_right_unit := fun f => by
    calc
      D.vcomp (G.map2 (F.map2 (B.rightUnitor f)))
          (D.vcomp (D.vcomp (G.map2 (F.comp f (B.id1 _))) (G.comp (F.map1 f) (F.map1 (B.id1 _))))
            (D.hcomp (D.id2 (G.map1 (F.map1 f))) (D.vcomp (G.map2 (F.id _)) (G.id (F.obj _)))))
        = D.vcomp (G.map2 (F.map2 (B.rightUnitor f)))
            (D.vcomp (G.map2 (F.comp f (B.id1 _)))
              (D.vcomp
                (D.vcomp (G.comp (F.map1 f) (F.map1 (B.id1 _)))
                  (D.hcomp (G.map2 (C.id2 (F.map1 f))) (G.map2 (F.id _))))
                (D.hcomp (D.id2 (G.map1 (F.map1 f))) (G.id (F.obj _))))) := by
          rw [G.map2_id, D.vcomp_assoc, D.vcomp_assoc,
            D.interchange, D.vcomp_id_left]
      _ = D.vcomp
            (G.map2 (C.vcomp (F.map2 (B.rightUnitor f))
              (C.vcomp (F.comp f (B.id1 _)) (C.hcomp (C.id2 (F.map1 f)) (F.id _)))))
            (D.vcomp (G.comp (F.map1 f) (C.id1 (F.obj _)))
              (D.hcomp (D.id2 (G.map1 (F.map1 f))) (G.id (F.obj _)))) := by
          rw [← G.comp_nat, G.map2_vcomp, G.map2_vcomp, D.vcomp_assoc, D.vcomp_assoc, D.vcomp_assoc]
      _ = D.rightUnitor (G.map1 (F.map1 f)) := by
          rw [F.comp_right_unit, G.comp_right_unit]

/-- A lax natural transformation between lax functors. -/
structure LaxTrans {B C : Bicategory} (F G : LaxFunctor B C) where
  app : (X : B.Obj) → C.Hom (F.obj X) (G.obj X)
  nat : {X Y : B.Obj} → (f : B.Hom X Y) →
    C.TwoCell (C.comp1 (G.map1 f) (app X)) (C.comp1 (app Y) (F.map1 f))
  nat_twoCell : ∀ {X Y : B.Obj} {f g : B.Hom X Y} (α : B.TwoCell f g),
    C.vcomp (nat g) (C.hcomp (G.map2 α) (C.id2 (app X))) =
      C.vcomp (C.hcomp (C.id2 (app Y)) (F.map2 α)) (nat f)
  nat_comp : ∀ {X Y Z : B.Obj} (g : B.Hom Y Z) (f : B.Hom X Y),
    C.vcomp (nat (B.comp1 g f)) (C.hcomp (G.comp g f) (C.id2 (app X))) =
      C.vcomp (C.hcomp (C.id2 (app Z)) (F.comp g f))
        (C.vcomp (C.assoc (app Z) (F.map1 g) (F.map1 f))
          (C.vcomp (C.hcomp (nat g) (C.id2 (F.map1 f)))
            (C.vcomp (C.assocInv (G.map1 g) (app Y) (F.map1 f))
              (C.vcomp (C.hcomp (C.id2 (G.map1 g)) (nat f))
                (C.assoc (G.map1 g) (G.map1 f) (app X))))))
  nat_id : ∀ X : B.Obj,
    C.vcomp (nat (B.id1 X)) (C.hcomp (G.id X) (C.id2 (app X))) =
      C.vcomp (C.hcomp (C.id2 (app X)) (F.id X))
        (C.vcomp (C.rightUnitorInv (app X)) (C.leftUnitor (app X)))

/-- A lax transformation is strict if its naturality 2-cells are identities along equalities. -/
def LaxTrans.IsStrict {B C : Bicategory} {F G : LaxFunctor B C}
    (α : LaxTrans F G) : Prop :=
  ∀ {X Y : B.Obj} (f : B.Hom X Y),
    ∃ h : C.comp1 (G.map1 f) (α.app X) = C.comp1 (α.app Y) (F.map1 f),
      α.nat f = eqToTwoCell h

/-- A lax transformation is pseudonatural if all its naturality 2-cells are invertible. -/
def LaxTrans.IsPseudo {B C : Bicategory} {F G : LaxFunctor B C}
    (α : LaxTrans F G) : Prop :=
  ∀ {X Y : B.Obj} (f : B.Hom X Y), TwoCell.IsIso (α.nat f)

/-- Predicate asserting that a lax transformation satisfies the given flavor. -/
def LaxTrans.HasFlavor {B C : Bicategory} {F G : LaxFunctor B C}
    (fl : Flavor) (α : LaxTrans F G) : Prop :=
  match fl with
  | .strict => α.IsStrict
  | .pseudo => α.IsPseudo
  | .lax => True

/-- An invertible modification `β ∘ α ≅ id_F` between a composite of lax transformations
    and the identity transformation on `F`. -/
structure CompIdMod {B C : Bicategory} {F G : LaxFunctor B C}
    (β : LaxTrans G F) (α : LaxTrans F G) where
  app : (X : B.Obj) → C.TwoCell (C.comp1 (β.app X) (α.app X)) (C.id1 (F.obj X))
  isIso : ∀ X : B.Obj, TwoCell.IsIso (app X)
  nat : ∀ {X Y : B.Obj} (f : B.Hom X Y),
    C.vcomp (C.vcomp (C.leftUnitorInv (F.map1 f)) (C.rightUnitor (F.map1 f)))
      (C.hcomp (C.id2 (F.map1 f)) (app X)) =
    C.vcomp (C.hcomp (app Y) (C.id2 (F.map1 f)))
      (C.vcomp (C.assocInv (β.app Y) (α.app Y) (F.map1 f))
        (C.vcomp (C.hcomp (C.id2 (β.app Y)) (α.nat f))
          (C.vcomp (C.assoc (β.app Y) (G.map1 f) (α.app X))
            (C.vcomp (C.hcomp (β.nat f) (C.id2 (α.app X)))
              (C.assocInv (F.map1 f) (β.app X) (α.app X))))))

/-- Isomorphism of bicategories at a given functor flavor (3 naive notions). -/
def IsoRel (fl : Flavor) (B C : Bicategory) : Prop :=
  ∃ (F : LaxFunctor B C) (G : LaxFunctor C B),
    F.HasFlavor fl ∧ G.HasFlavor fl ∧
    compLax G F = idLax B ∧ compLax F G = idLax C

/-- Data for a biadjunction between bicategories. -/
structure BiAdjData (B C : Bicategory) where
  leftAdj : LaxFunctor B C
  rightAdj : LaxFunctor C B
  unit : LaxTrans (idLax B) (compLax rightAdj leftAdj)
  counit : LaxTrans (compLax leftAdj rightAdj) (idLax C)
  triLeft : ∀ X : B.Obj,
    C.TwoCell (C.comp1 (counit.app (leftAdj.obj X)) (leftAdj.map1 (unit.app X)))
      (C.id1 (leftAdj.obj X))
  triLeftIso : ∀ X : B.Obj, TwoCell.IsIso (triLeft X)
  triRight : ∀ Y : C.Obj,
    B.TwoCell (B.comp1 (rightAdj.map1 (counit.app Y)) (unit.app (rightAdj.obj Y)))
      (B.id1 (rightAdj.obj Y))
  triRightIso : ∀ Y : C.Obj, TwoCell.IsIso (triRight Y)

/-- Flavor predicate for a biadjunction. -/
def BiAdjData.HasFlavor {B C : Bicategory} (fFl tFl : Flavor) (a : BiAdjData B C) : Prop :=
  a.leftAdj.HasFlavor fFl ∧ a.rightAdj.HasFlavor fFl ∧
  a.unit.HasFlavor tFl ∧ a.counit.HasFlavor tFl

/-- Biadjunction between bicategories at given functor and transformation flavors (9 naive notions). -/
def AdjRel (fFl tFl : Flavor) (B C : Bicategory) : Prop :=
  ∃ a : BiAdjData B C, a.HasFlavor fFl tFl

/-- Data for a biequivalence (adjoint equivalence) between bicategories. -/
structure BiEquivData (B C : Bicategory) extends BiAdjData B C where
  unitInv : LaxTrans (compLax rightAdj leftAdj) (idLax B)
  counitInv : LaxTrans (idLax C) (compLax leftAdj rightAdj)
  unitLeft : CompIdMod unitInv unit
  unitRight : CompIdMod unit unitInv
  counitLeft : CompIdMod counitInv counit
  counitRight : CompIdMod counit counitInv

/-- Flavor predicate for a biequivalence. -/
def BiEquivData.HasFlavor {B C : Bicategory} (fFl tFl : Flavor) (e : BiEquivData B C) : Prop :=
  e.toBiAdjData.HasFlavor fFl tFl ∧
  e.unitInv.HasFlavor tFl ∧ e.counitInv.HasFlavor tFl

/-- Biequivalence between bicategories at given functor and transformation flavors (9 naive notions). -/
def EquivRel (fFl tFl : Flavor) (B C : Bicategory) : Prop :=
  ∃ e : BiEquivData B C, e.HasFlavor fFl tFl

/--
Main theorem for MO 390881:
Complete classification of collapses, implication hierarchy, and strict separations /
incomparabilities among the 22 naive notions of equality, isomorphism, biequivalence,
and biadjunction between bicategories.
-/
theorem main :
    -- Part 1: The 6 collapses (degeneracies), reducing 22 naive notions to 16
    (∀ B C, IsoRel .lax B C ↔ IsoRel .pseudo B C) ∧
    (∀ fFl B C, EquivRel fFl .lax B C ↔ EquivRel fFl .pseudo B C) ∧
    (∀ tFl B C, EquivRel .lax tFl B C ↔ EquivRel .pseudo tFl B C) ∧
    -- Part 2: Complete implication hierarchy (preorder)
    (∀ B C, B = C → IsoRel .strict B C) ∧
    (∀ f1 f2 B C, Flavor.le f1 f2 → IsoRel f1 B C → IsoRel f2 B C) ∧
    (∀ fFl B C, IsoRel fFl B C → EquivRel fFl .pseudo B C) ∧
    (∀ fFl B C, B.IsStrictlyUnital → C.IsStrictlyUnital →
      IsoRel fFl B C → EquivRel fFl .strict B C) ∧
    (∀ f1 f2 t1 t2 B C, Flavor.le f1 f2 → Flavor.le t1 t2 →
      EquivRel f1 t1 B C → EquivRel f2 t2 B C) ∧
    (∀ fFl tFl B C, EquivRel fFl tFl B C → AdjRel fFl tFl B C) ∧
    (∀ f1 f2 t1 t2 B C, Flavor.le f1 f2 → Flavor.le t1 t2 →
      AdjRel f1 t1 B C → AdjRel f2 t2 B C) ∧
    -- Part 3: Strict separations and incomparabilities
    (∃ B C, IsoRel .strict B C ∧ B ≠ C) ∧
    (∃ B C, B.IsStrictlyUnital ∧ C.IsStrictlyUnital ∧
      IsoRel .pseudo B C ∧ ¬ AdjRel .strict .lax B C ∧ ¬ AdjRel .strict .lax C B) ∧
    (∃ B C, B.IsStrictlyUnital ∧ C.IsStrictlyUnital ∧
      AdjRel .strict .strict B C ∧ ¬ EquivRel .lax .lax B C) ∧
    (∃ B C, B.IsStrictlyUnital ∧ C.IsStrictlyUnital ∧
      EquivRel .strict .pseudo B C ∧ ¬ AdjRel .lax .strict B C ∧ ¬ AdjRel .lax .strict C B) ∧
    (∃ B C, B.IsStrictlyUnital ∧ C.IsStrictlyUnital ∧
      AdjRel .strict .lax B C ∧ ¬ AdjRel .lax .pseudo B C ∧ ¬ AdjRel .lax .pseudo C B) ∧
    (∃ (B C : Bicategory) (a : BiAdjData B C),
      B.IsStrictlyUnital ∧ C.IsStrictlyUnital ∧
      a.HasFlavor .lax .lax ∧ ¬ a.leftAdj.IsPseudo) := by
  sorry

end OMA.S_mo_390881
