import Mathlib.Logic.Equiv.Defs

/-
  MO-179441: Compact objects and ind-objects in triangulated categories.
  https://mathoverflow.net/questions/179441/

  Let T be a triangulated category with countable coproducts and S a full
  subcategory of compact objects (for instance, S = T^c compactly generating T).
  We formalize the exact relationship and obstruction between T, the category
  of sequential ind-objects Ind_N(S), and restricted representable presheaves:
    1. Restricted Yoneda h_S is fully faithful on S, cohomological on all
       distinguished triangles, and conservative on objects and isomorphisms
       whenever S compactly generates T.
    2. For every sequential system X = (X_n) and Milnor homotopy colimit M,
       Hom_T(C, M) is canonically bijective to colim_n Hom_T(C, X_n) for every
       compact object C.
    3. For every target Y, the Milnor short exact sequence
         0 -> lim^1 Hom_T(Sigma X_n, Y) -> Hom_T(M, Y) -> lim Hom_T(X_n, Y) -> 0
       holds, and when all X_n lie in S, ker(pi) = im(delta) equals the ideal
       of S-phantom maps from M to Y.
    4. Every monomorphism and every epimorphism in a triangulated category
       splits, whereas the 2-adic inverse system (Int, * 2) has nontrivial lim^1.
    5. Concrete non-degenerate triangulated witness (homotopy category of chain
       complexes of abelian groups) carrying an explicit nonzero phantom map
       out of a Milnor homotopy colimit of compact objects.
-/

namespace OMA.S_mo_179441

universe u

/-- A preadditive category with a zero object. -/
structure AddCat.{w} where
  Obj : Type w
  Hom : Obj → Obj → Type w
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  zero : ∀ {X Y}, Hom X Y
  add : ∀ {X Y}, Hom X Y → Hom X Y → Hom X Y
  neg : ∀ {X Y}, Hom X Y → Hom X Y
  add_assoc : ∀ {X Y} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  add_comm : ∀ {X Y} (f g : Hom X Y), add f g = add g f
  add_zero : ∀ {X Y} (f : Hom X Y), add f zero = f
  add_neg : ∀ {X Y} (f : Hom X Y), add f (neg f) = zero
  comp_zero : ∀ {X Y Z} (f : Hom Y Z), comp f (zero : Hom X Y) = zero
  zero_comp : ∀ {X Y Z} (f : Hom X Y), comp (zero : Hom Y Z) f = zero
  comp_add : ∀ {X Y Z} (h : Hom Y Z) (f g : Hom X Y),
    comp h (add f g) = add (comp h f) (comp h g)
  add_comp : ∀ {X Y Z} (g h : Hom Y Z) (f : Hom X Y),
    comp (add g h) f = add (comp g f) (comp h f)
  zeroObj : Obj
  hom_from_zeroObj : ∀ X (f : Hom zeroObj X), f = zero
  hom_to_zeroObj : ∀ X (f : Hom X zeroObj), f = zero

/-- An isomorphism in a preadditive category. -/
def IsIso (C : AddCat.{u}) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- A monomorphism in a preadditive category. -/
def IsMono (C : AddCat.{u}) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ W (u v : C.Hom W X), C.comp f u = C.comp f v → u = v

/-- An epimorphism in a preadditive category. -/
def IsEpi (C : AddCat.{u}) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ W (u v : C.Hom Y W), C.comp u f = C.comp v f → u = v

/-- A triangulated category with shift autoequivalence and Verdier axioms. -/
structure TriCat.{w} extends AddCat.{w} where
  shift : Obj → Obj
  shiftInv : Obj → Obj
  shiftMap : ∀ {X Y}, Hom X Y → Hom (shift X) (shift Y)
  shiftInvMap : ∀ {X Y}, Hom X Y → Hom (shiftInv X) (shiftInv Y)
  shiftMap_id : ∀ X, shiftMap (id X) = id (shift X)
  shiftMap_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
    shiftMap (comp g f) = comp (shiftMap g) (shiftMap f)
  shiftMap_add : ∀ {X Y} (f g : Hom X Y),
    shiftMap (add f g) = add (shiftMap f) (shiftMap g)
  shiftInvMap_id : ∀ X, shiftInvMap (id X) = id (shiftInv X)
  shiftInvMap_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
    shiftInvMap (comp g f) = comp (shiftInvMap g) (shiftInvMap f)
  shiftInvMap_add : ∀ {X Y} (f g : Hom X Y),
    shiftInvMap (add f g) = add (shiftInvMap f) (shiftInvMap g)
  shiftUnit : ∀ X, Hom X (shiftInv (shift X))
  shiftUnitInv : ∀ X, Hom (shiftInv (shift X)) X
  shiftUnit_inv : ∀ X, comp (shiftUnitInv X) (shiftUnit X) = id X
  shiftUnit_inv' : ∀ X, comp (shiftUnit X) (shiftUnitInv X) = id (shiftInv (shift X))
  shiftUnit_nat : ∀ {X Y} (f : Hom X Y),
    comp (shiftInvMap (shiftMap f)) (shiftUnit X) = comp (shiftUnit Y) f
  shiftCounit : ∀ X, Hom (shift (shiftInv X)) X
  shiftCounitInv : ∀ X, Hom X (shift (shiftInv X))
  shiftCounit_inv : ∀ X, comp (shiftCounit X) (shiftCounitInv X) = id X
  shiftCounit_inv' : ∀ X, comp (shiftCounitInv X) (shiftCounit X) = id (shift (shiftInv X))
  shiftCounit_nat : ∀ {X Y} (f : Hom X Y),
    comp f (shiftCounit X) = comp (shiftCounit Y) (shiftMap (shiftInvMap f))
  shift_triangle : ∀ X, comp (shiftCounit (shift X)) (shiftMap (shiftUnit X)) = id (shift X)
  DistTri : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom Z (shift X) → Prop
  tri_id : ∀ X, DistTri (id X) (zero : Hom X zeroObj) (zero : Hom zeroObj (shift X))
  tri_cone : ∀ {X Y} (f : Hom X Y), ∃ (Z : Obj) (g : Hom Y Z) (h : Hom Z (shift X)), DistTri f g h
  tri_rot_fwd : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)},
    DistTri f g h → DistTri g h (neg (shiftMap f))
  tri_rot_bwd : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)},
    DistTri g h (neg (shiftMap f)) → DistTri f g h
  tri_iso : ∀ {X Y Z X' Y' Z'}
      {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)}
      {f' : Hom X' Y'} {g' : Hom Y' Z'} {h' : Hom Z' (shift X')}
      (u : Hom X X') (v : Hom Y Y') (w : Hom Z Z'),
    IsIso toAddCat u → IsIso toAddCat v → IsIso toAddCat w →
    comp v f = comp f' u → comp w g = comp g' v → comp (shiftMap u) h = comp h' w →
    DistTri f g h → DistTri f' g' h'
  tri_mor : ∀ {X Y Z X' Y' Z'}
      {f : Hom X Y} {g : Hom Y Z} {h : Hom Z (shift X)}
      {f' : Hom X' Y'} {g' : Hom Y' Z'} {h' : Hom Z' (shift X')}
      (u : Hom X X') (v : Hom Y Y'),
    DistTri f g h → DistTri f' g' h' → comp v f = comp f' u →
    ∃ w : Hom Z Z', comp w g = comp g' v ∧ comp (shiftMap u) h = comp h' w

/-- Countable coproducts in a preadditive category. -/
structure HasCountableCoproducts (C : AddCat.{u}) where
  coprod : (Nat → C.Obj) → C.Obj
  inj : ∀ (X : Nat → C.Obj) (n : Nat), C.Hom (X n) (coprod X)
  desc : ∀ (X : Nat → C.Obj) (Y : C.Obj), (∀ n, C.Hom (X n) Y) → C.Hom (coprod X) Y
  desc_inj : ∀ (X : Nat → C.Obj) (Y : C.Obj) (u : ∀ n, C.Hom (X n) Y) (n : Nat),
    C.comp (desc X Y u) (inj X n) = u n
  desc_uniq : ∀ (X : Nat → C.Obj) (Y : C.Obj) (u : ∀ n, C.Hom (X n) Y) (g : C.Hom (coprod X) Y),
    (∀ n, C.comp g (inj X n) = u n) → g = desc X Y u

/-- Finite sum of coordinate morphisms into a countable coproduct. -/
def finSumCoprod (C : AddCat.{u}) (hc : HasCountableCoproducts C)
    (X : Nat → C.Obj) (A : C.Obj) (f : ∀ n, C.Hom A (X n)) : Nat → C.Hom A (hc.coprod X)
  | 0 => C.zero
  | n + 1 => C.add (finSumCoprod C hc X A f n) (C.comp (hc.inj X n) (f n))

/-- An object is compact if every morphism into a countable coproduct factors through a finite subsum. -/
def IsCompactObj (C : AddCat.{u}) (hc : HasCountableCoproducts C) (A : C.Obj) : Prop :=
  ∀ (X : Nat → C.Obj) (g : C.Hom A (hc.coprod X)),
    ∃ (N : Nat) (f : ∀ n, C.Hom A (X n)),
      (∀ n, N ≤ n → f n = C.zero) ∧ g = finSumCoprod C hc X A f N

/-- A shift-closed family S of compact objects compactly generates T if it detects zero objects. -/
def CompactlyGenerates (T : TriCat.{u}) (hc : HasCountableCoproducts T.toAddCat)
    (S : T.Obj → Prop) : Prop :=
  (∀ C, S C → IsCompactObj T.toAddCat hc C) ∧
  (∀ C, S C → S (T.shift C) ∧ S (T.shiftInv C)) ∧
  (∀ X, (∀ C, S C → ∀ f : T.Hom C X, f = T.zero) → T.id X = T.zero)

/-- Natural transformation between restricted representable presheaves on S. -/
structure NatTransS (C : AddCat.{u}) (S : C.Obj → Prop) (X Y : C.Obj) where
  app : ∀ (A : C.Obj), S A → C.Hom A X → C.Hom A Y
  nat : ∀ {A B : C.Obj} (hA : S A) (hB : S B) (u : C.Hom A B) (α : C.Hom B X),
    app A hA (C.comp α u) = C.comp (app B hB α) u

/-- The restricted Yoneda map on morphisms. -/
def restYonedaMap (C : AddCat.{u}) (S : C.Obj → Prop) {X Y : C.Obj} (f : C.Hom X Y) :
    NatTransS C S X Y where
  app := fun _ _ α => C.comp f α
  nat := fun _ _ u α => (C.comp_assoc f α u).symm

/-- The ideal of S-phantom maps in a preadditive category. -/
def IsPhantom (C : AddCat.{u}) (S : C.Obj → Prop) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ (A : C.Obj), S A → ∀ α : C.Hom A X, C.comp f α = C.zero

/-- A sequential inductive system (object of Ind_N(C)). -/
structure IndSeqObj (C : AddCat.{u}) where
  obj : Nat → C.Obj
  step : ∀ n, C.Hom (obj n) (obj (n + 1))

/-- Iterated transition morphism X_n -> X_{n+k} in a sequential system. -/
def IndSeqObj.stepIter {C : AddCat.{u}} (X : IndSeqObj C) (n : Nat) :
    ∀ k : Nat, C.Hom (X.obj n) (X.obj (n + k))
  | 0 => C.id (X.obj n)
  | k + 1 => C.comp (X.step (n + k)) (X.stepIter n k)

/-- Transition morphism X_n -> X_m for n <= m. -/
def IndSeqObj.trans {C : AddCat.{u}} (X : IndSeqObj C) {n m : Nat} (h : n ≤ m) :
    C.Hom (X.obj n) (X.obj m) :=
  Nat.add_sub_of_le h ▸ X.stepIter n (m - n)

/-- Equivalence relation defining colim_n Hom_C(A, X_n) = Hom_{Ind_N}(iota(A), X). -/
def ColimRel (C : AddCat.{u}) (A : C.Obj) (X : IndSeqObj C)
    (p q : Sigma (fun n => C.Hom A (X.obj n))) : Prop :=
  ∃ (k : Nat) (hp : p.1 ≤ k) (hq : q.1 ≤ k),
    C.comp (X.trans hp) p.2 = C.comp (X.trans hq) q.2

/-- The canonical Hom-set Hom_{Ind_N(C)}(iota(A), X) = colim_n Hom_C(A, X_n). -/
def ColimHom (C : AddCat.{u}) (A : C.Obj) (X : IndSeqObj C) : Type u :=
  Quot (ColimRel C A X)

/-- The shift-difference morphism id - shift_f on the countable coproduct of X_n. -/
def milnorDiff (C : AddCat.{u}) (hc : HasCountableCoproducts C) (X : IndSeqObj C) :
    C.Hom (hc.coprod X.obj) (hc.coprod X.obj) :=
  hc.desc X.obj (hc.coprod X.obj)
    (fun n => C.add (hc.inj X.obj n) (C.neg (C.comp (hc.inj X.obj (n + 1)) (X.step n))))

/-- M is a Milnor homotopy colimit of X if it fits into the Milnor distinguished triangle. -/
def IsMilnorHocolim (T : TriCat.{u}) (hc : HasCountableCoproducts T.toAddCat)
    (X : IndSeqObj T.toAddCat) (M : T.Obj)
    (κ : T.Hom (hc.coprod X.obj) M) (bd : T.Hom M (T.shift (hc.coprod X.obj))) : Prop :=
  T.DistTri (milnorDiff T.toAddCat hc X) κ bd

/-- Sequential inverse system of abelian groups. -/
structure InvSys.{w} where
  A : Nat → Type w
  zero : ∀ n, A n
  add : ∀ {n}, A n → A n → A n
  neg : ∀ {n}, A n → A n
  d : ∀ n, A (n + 1) → A n

/-- Elements of lim_n A_n. -/
def InvLim (S : InvSys.{u}) : Type u :=
  { a : ∀ n, S.A n // ∀ n, S.d n (a (n + 1)) = a n }

/-- The Milnor coboundary operator (Delta a)_n = a_n - d_n(a_{n+1}). -/
def lim1Delta (S : InvSys.{u}) (a : ∀ n, S.A n) (n : Nat) : S.A n :=
  S.add (a n) (S.neg (S.d n (a (n + 1))))

/-- Equivalence relation defining lim^1_n A_n = coker(Delta). -/
def Lim1Rel (S : InvSys.{u}) (u v : ∀ n, S.A n) : Prop :=
  ∃ a : ∀ n, S.A n, ∀ n, S.add (u n) (S.neg (v n)) = lim1Delta S a n

/-- First derived inverse limit lim^1_n A_n. -/
def Lim1 (S : InvSys.{u}) : Type u :=
  Quot (Lim1Rel S)

/-- Inverse system Hom_C(X_n, Y) induced by a sequential system X. -/
def homInvSys (C : AddCat.{u}) (X : IndSeqObj C) (Y : C.Obj) : InvSys.{u} where
  A := fun n => C.Hom (X.obj n) Y
  zero := fun _ => C.zero
  add := fun f g => C.add f g
  neg := fun f => C.neg f
  d := fun n f => C.comp f (X.step n)

/-- Shifted inverse system Hom_T(Sigma X_n, Y) induced by a sequential system X. -/
def shiftHomInvSys (T : TriCat.{u}) (X : IndSeqObj T.toAddCat) (Y : T.Obj) : InvSys.{u} where
  A := fun n => T.Hom (T.shift (X.obj n)) Y
  zero := fun _ => T.zero
  add := fun f g => T.add f g
  neg := fun f => T.neg f
  d := fun n f => T.comp f (T.shiftMap (X.step n))

/-- The concrete 2-adic inverse system (Int, * 2). -/
def twoAdicInvSys : InvSys.{0} where
  A := fun _ => Int
  zero := fun _ => 0
  add := fun x y => x + y
  neg := fun x => -x
  d := fun _ x => 2 * x

/-- Main theorem for MO-179441: exact comparison and lim^1 / phantom obstruction
    between a compactly generated triangulated category and its ind-category. -/
theorem main :
    -- Part 1: Restricted Yoneda h_S is fully faithful on S, cohomological on all
    -- distinguished triangles, and conservative on objects and isomorphisms when S generates T.
    (∀ (T : TriCat.{1}) (hc : HasCountableCoproducts T.toAddCat) (S : T.Obj → Prop),
      (∀ C D, S C → S D →
        Function.Bijective (fun f : T.Hom C D => restYonedaMap T.toAddCat S f)) ∧
      (∀ {X Y Z} {f : T.Hom X Y} {g : T.Hom Y Z} {h : T.Hom Z (T.shift X)},
        T.DistTri f g h →
        ∀ C, S C → ∀ β : T.Hom C Y, T.comp g β = T.zero ↔ ∃ α : T.Hom C X, T.comp f α = β) ∧
      (CompactlyGenerates T hc S →
        (∀ X, (∀ C, S C → ∀ α : T.Hom C X, α = T.zero) → T.id X = T.zero) ∧
        (∀ {X Y} (f : T.Hom X Y),
          (∀ C, S C → Function.Bijective (fun α : T.Hom C X => T.comp f α)) →
          IsIso T.toAddCat f))) ∧
    -- Part 2: For every sequential system X and Milnor homotopy colimit M,
    -- Hom_{Ind_N}(iota(C), X) = colim_n Hom_T(C, X_n) -> Hom_T(C, M) is bijective for compact C.
    (∀ (T : TriCat.{1}) (hc : HasCountableCoproducts T.toAddCat)
       (X : IndSeqObj T.toAddCat) (M : T.Obj)
       (κ : T.Hom (hc.coprod X.obj) M) (bd : T.Hom M (T.shift (hc.coprod X.obj))),
      IsMilnorHocolim T hc X M κ bd →
      ∀ C, IsCompactObj T.toAddCat hc C →
        ∃ Φ : ColimHom T.toAddCat C X → T.Hom C M,
          (∀ n (u : T.Hom C (X.obj n)),
            Φ (Quot.mk _ ⟨n, u⟩) = T.comp κ (T.comp (hc.inj X.obj n) u)) ∧
          Function.Bijective Φ) ∧
    -- Part 3: Milnor lim^1 short exact sequence and exact characterization of phantom maps.
    (∀ (T : TriCat.{1}) (hc : HasCountableCoproducts T.toAddCat)
       (X : IndSeqObj T.toAddCat) (M : T.Obj)
       (κ : T.Hom (hc.coprod X.obj) M) (bd : T.Hom M (T.shift (hc.coprod X.obj)))
       (Y : T.Obj),
      IsMilnorHocolim T hc X M κ bd →
      ∃ (δ : Lim1 (shiftHomInvSys T X Y) → T.Hom M Y)
        (π : T.Hom M Y → InvLim (homInvSys T.toAddCat X Y)),
        (∀ u n, (π u).val n = T.comp u (T.comp κ (hc.inj X.obj n))) ∧
        Function.Injective δ ∧
        Function.Surjective π ∧
        (∀ u, (∀ n, (π u).val n = T.zero) ↔ ∃ ξ, δ ξ = u) ∧
        (∀ S : T.Obj → Prop,
          (∀ C, S C → IsCompactObj T.toAddCat hc C) →
          (∀ n, S (X.obj n)) →
          ∀ u : T.Hom M Y, IsPhantom T.toAddCat S u ↔ (∀ n, (π u).val n = T.zero))) ∧
    -- Part 4: Every mono and epi in a triangulated category splits, and lim^1(Int, * 2) != 0.
    ((∀ (T : TriCat.{1}) {X Y : T.Obj} (f : T.Hom X Y),
        (IsMono T.toAddCat f → ∃ r : T.Hom Y X, T.comp r f = T.id X) ∧
        (IsEpi T.toAddCat f → ∃ s : T.Hom Y X, T.comp f s = T.id Y)) ∧
     (∃ ξ₁ ξ₂ : Lim1 twoAdicInvSys, ξ₁ ≠ ξ₂)) ∧
    -- Part 5: Concrete non-degenerate triangulated category witness (homotopy category of
    -- chain complexes of abelian groups) carrying an explicit nonzero phantom map out of
    -- a Milnor homotopy colimit of compact objects.
    (∃ (T : TriCat.{1}) (hc : HasCountableCoproducts T.toAddCat)
       (S : T.Obj → Prop) (X : IndSeqObj T.toAddCat) (M : T.Obj)
       (κ : T.Hom (hc.coprod X.obj) M) (bd : T.Hom M (T.shift (hc.coprod X.obj)))
       (Y : T.Obj) (φ : T.Hom M Y),
      (∀ C, S C → IsCompactObj T.toAddCat hc C) ∧
      (∀ C, S C → S (T.shift C) ∧ S (T.shiftInv C)) ∧
      (∀ n, S (X.obj n)) ∧
      IsMilnorHocolim T hc X M κ bd ∧
      IsPhantom T.toAddCat S φ ∧
      φ ≠ T.zero) := by
  sorry

end OMA.S_mo_179441
