import Mathlib.Logic.Basic

/-!
# Additivization of Functors in an Abelian Monoidal Category (MO 362283)

Formalizes the cross-effect and additivization of endofunctors on an additive
category with kernels and cokernels (in particular, any abelian category),
resolving Lemma 2.9 of Baues-Jibladze-Tonks and both remarks in MO 362283:

1. For every reduced endofunctor `F` (`F(0) = 0`), its additivization
   `F^add(A) = coker(F(A|A) -> F(A + A) -> F(A))` is a genuine additive functor
   and satisfies the universal property of the left adjoint to the inclusion
   of additive endofunctors into reduced endofunctors.
2. (BJT Lemma 2.9 without right additivity) If `G1, G2` are reduced endofunctors
   and `G1` preserves reflexive coequalizers (which holds for non-additive
   functors such as `M o -` in linear operads), then `G1^add o G2^add` is
   canonically the universal additivization of `G1 o G2` (in particular,
   `L(L(X)) ≅ (L0 o L0)^add(X)`).
3. (Remark 2) Any endofunctor preserving all cokernels in an additive category
   with cokernels is automatically reduced and additive, explaining why the
   literal cokernel-preservation hypothesis in BJT forces additivity while
   reflexive-coequalizer preservation is the genuine non-additive condition.
4. (Remark 1) For a non-reduced endofunctor `F`, the raw cross-effect
   `F(0|0)` is zero and `F(0) -> F^add(0)` is an isomorphism, whereas the
   reduction `Fbar(A) = coker(F(0) -> F(A))` is a reduced endofunctor
   splitting `F(A) ≅ F(0) + Fbar(A)`.
-/

namespace OMA.S_mo_362283

/-- An additive category with binary biproducts, kernels, and cokernels
    (a pre-abelian category; every abelian category is an instance). -/
structure PreAbelianCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  zero : ∀ {X Y : Obj}, Hom X Y
  add : ∀ {X Y : Obj}, Hom X Y → Hom X Y → Hom X Y
  neg : ∀ {X Y : Obj}, Hom X Y → Hom X Y
  add_assoc : ∀ {X Y : Obj} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  add_comm : ∀ {X Y : Obj} (f g : Hom X Y), add f g = add g f
  zero_add : ∀ {X Y : Obj} (f : Hom X Y), add zero f = f
  add_neg : ∀ {X Y : Obj} (f : Hom X Y), add f (neg f) = zero
  comp_add : ∀ {X Y Z : Obj} (g : Hom Y Z) (f1 f2 : Hom X Y),
    comp g (add f1 f2) = add (comp g f1) (comp g f2)
  add_comp : ∀ {X Y Z : Obj} (g1 g2 : Hom Y Z) (f : Hom X Y),
    comp (add g1 g2) f = add (comp g1 f) (comp g2 f)
  comp_zero : ∀ {X Y Z : Obj} (g : Hom Y Z), comp g (zero (X := X) (Y := Y)) = zero
  zero_comp : ∀ {X Y Z : Obj} (f : Hom X Y), comp (zero (X := Y) (Y := Z)) f = zero
  zeroObj : Obj
  zeroObj_id : id zeroObj = zero
  biprod : Obj → Obj → Obj
  inl : ∀ {X Y : Obj}, Hom X (biprod X Y)
  inr : ∀ {X Y : Obj}, Hom Y (biprod X Y)
  fst : ∀ {X Y : Obj}, Hom (biprod X Y) X
  snd : ∀ {X Y : Obj}, Hom (biprod X Y) Y
  fst_inl : ∀ {X Y : Obj}, comp (fst (X := X) (Y := Y)) inl = id X
  snd_inr : ∀ {X Y : Obj}, comp (snd (X := X) (Y := Y)) inr = id Y
  fst_inr : ∀ {X Y : Obj}, comp (fst (X := X) (Y := Y)) inr = zero
  snd_inl : ∀ {X Y : Obj}, comp (snd (X := X) (Y := Y)) inl = zero
  biprod_id : ∀ {X Y : Obj},
    add (comp (inl (X := X) (Y := Y)) fst) (comp inr snd) = id (biprod X Y)
  kerObj : ∀ {X Y : Obj}, Hom X Y → Obj
  kerMap : ∀ {X Y : Obj} (f : Hom X Y), Hom (kerObj f) X
  comp_kerMap : ∀ {X Y : Obj} (f : Hom X Y), comp f (kerMap f) = zero
  kerLift : ∀ {X Y Z : Obj} (f : Hom X Y) (u : Hom Z X),
    comp f u = zero → Hom Z (kerObj f)
  kerMap_kerLift : ∀ {X Y Z : Obj} (f : Hom X Y) (u : Hom Z X) (h : comp f u = zero),
    comp (kerMap f) (kerLift f u h) = u
  kerMap_mono : ∀ {X Y Z : Obj} (f : Hom X Y) (u v : Hom Z (kerObj f)),
    comp (kerMap f) u = comp (kerMap f) v → u = v
  cokerObj : ∀ {X Y : Obj}, Hom X Y → Obj
  cokerMap : ∀ {X Y : Obj} (f : Hom X Y), Hom Y (cokerObj f)
  cokerMap_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (cokerMap f) f = zero
  cokerDesc : ∀ {X Y Z : Obj} (f : Hom X Y) (u : Hom Y Z),
    comp u f = zero → Hom (cokerObj f) Z
  cokerDesc_cokerMap : ∀ {X Y Z : Obj} (f : Hom X Y) (u : Hom Y Z) (h : comp u f = zero),
    comp (cokerDesc f u h) (cokerMap f) = u
  cokerMap_epi : ∀ {X Y Z : Obj} (f : Hom X Y) (u v : Hom (cokerObj f) Z),
    comp u (cokerMap f) = comp v (cokerMap f) → u = v

/-- Pairing into a biproduct: `<f, g> : Z -> X + Y`. -/
def prodLift (C : PreAbelianCat) {X Y Z : C.Obj} (f : C.Hom Z X) (g : C.Hom Z Y) :
    C.Hom Z (C.biprod X Y) :=
  C.add (C.comp C.inl f) (C.comp C.inr g)

/-- The addition/fold morphism `nabla : X + X -> X`. -/
def nabla (C : PreAbelianCat) (X : C.Obj) : C.Hom (C.biprod X X) X :=
  C.add C.fst C.snd

/-- A morphism is an isomorphism if it has a two-sided inverse. -/
def IsIso (C : PreAbelianCat) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- An object is a zero object if its identity morphism equals zero. -/
def IsZeroObj (C : PreAbelianCat) (X : C.Obj) : Prop :=
  C.id X = C.zero

/-- `q : B -> Q` is a cokernel of `u : A -> B`. -/
def IsCoker (C : PreAbelianCat) {A B Q : C.Obj} (u : C.Hom A B) (q : C.Hom B Q) : Prop :=
  C.comp q u = C.zero ∧
  ∀ {Z : C.Obj} (v : C.Hom B Z), C.comp v u = C.zero →
    ∃ w : C.Hom Q Z, C.comp w q = v ∧ ∀ w' : C.Hom Q Z, C.comp w' q = v → w' = w

/-- `q : B -> Q` is a coequalizer of `d0, d1 : A -> B`. -/
def IsCoequalizer (C : PreAbelianCat) {A B Q : C.Obj}
    (d0 d1 : C.Hom A B) (q : C.Hom B Q) : Prop :=
  C.comp q d0 = C.comp q d1 ∧
  ∀ {Z : C.Obj} (v : C.Hom B Z), C.comp v d0 = C.comp v d1 →
    ∃ w : C.Hom Q Z, C.comp w q = v ∧ ∀ w' : C.Hom Q Z, C.comp w' q = v → w' = w

/-- An endofunctor on `C` (not assumed additive or reduced). -/
structure EndoFunctor (C : PreAbelianCat) where
  obj : C.Obj → C.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → C.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = C.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = C.comp (map g) (map f)

/-- Composition of endofunctors. -/
def EndoFunctor.comp {C : PreAbelianCat} (G F : EndoFunctor C) : EndoFunctor C where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- A natural transformation between endofunctors. -/
structure NatTrans {C : PreAbelianCat} (F G : EndoFunctor C) where
  app : ∀ X : C.Obj, C.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    C.comp (G.map f) (app X) = C.comp (app Y) (F.map f)

/-- Vertical composition of natural transformations. -/
def NatTrans.comp {C : PreAbelianCat} {F G H : EndoFunctor C}
    (β : NatTrans G H) (α : NatTrans F G) : NatTrans F H where
  app X := C.comp (β.app X) (α.app X)
  naturality f := by
    rw [← C.comp_assoc, β.naturality, C.comp_assoc, α.naturality, ← C.comp_assoc]

/-- Whiskering on the left: `G(α) : G o F1 => G o F2`. -/
def NatTrans.whiskerLeft {C : PreAbelianCat} (G : EndoFunctor C)
    {F1 F2 : EndoFunctor C} (α : NatTrans F1 F2) :
    NatTrans (EndoFunctor.comp G F1) (EndoFunctor.comp G F2) where
  app X := G.map (α.app X)
  naturality f := by
    change C.comp (G.map (F2.map f)) (G.map (α.app _)) =
      C.comp (G.map (α.app _)) (G.map (F1.map f))
    rw [← G.map_comp, ← G.map_comp, α.naturality]

/-- Whiskering on the right: `β_F : G1 o F => G2 o F`. -/
def NatTrans.whiskerRight {C : PreAbelianCat} {G1 G2 : EndoFunctor C}
    (β : NatTrans G1 G2) (F : EndoFunctor C) :
    NatTrans (EndoFunctor.comp G1 F) (EndoFunctor.comp G2 F) where
  app X := β.app (F.obj X)
  naturality f := β.naturality (F.map f)

/-- An endofunctor is reduced if `F(0)` is a zero object. -/
def IsReduced {C : PreAbelianCat} (F : EndoFunctor C) : Prop :=
  IsZeroObj C (F.obj C.zeroObj)

/-- An endofunctor is additive if it preserves addition of morphisms. -/
def IsAdditive {C : PreAbelianCat} (F : EndoFunctor C) : Prop :=
  ∀ {X Y : C.Obj} (f g : C.Hom X Y), F.map (C.add f g) = C.add (F.map f) (F.map g)

/-- An endofunctor preserves all cokernels. -/
def PreservesCokernels {C : PreAbelianCat} (F : EndoFunctor C) : Prop :=
  ∀ {A B Q : C.Obj} (u : C.Hom A B) (q : C.Hom B Q),
    IsCoker C u q → IsCoker C (F.map u) (F.map q)

/-- An endofunctor preserves reflexive coequalizers. -/
def PreservesReflCoequalizers {C : PreAbelianCat} (F : EndoFunctor C) : Prop :=
  ∀ {A B Q : C.Obj} (d0 d1 : C.Hom A B) (s : C.Hom B A) (q : C.Hom B Q),
    C.comp d0 s = C.id B → C.comp d1 s = C.id B →
    IsCoequalizer C d0 d1 q → IsCoequalizer C (F.map d0) (F.map d1) (F.map q)

/-- The canonical projection `F(A + B) -> F(A) + F(B)` used to define the
    second cross-effect. -/
def crossProj {C : PreAbelianCat} (F : EndoFunctor C) (A B : C.Obj) :
    C.Hom (F.obj (C.biprod A B)) (C.biprod (F.obj A) (F.obj B)) :=
  prodLift C (F.map C.fst) (F.map C.snd)

/-- The second cross-effect object `F(A|B) := ker(F(A + B) -> F(A) + F(B))`. -/
def crossEffectObj {C : PreAbelianCat} (F : EndoFunctor C) (A B : C.Obj) : C.Obj :=
  C.kerObj (crossProj F A B)

/-- The kernel inclusion `F(A|B) -> F(A + B)`. -/
def crossEffectInc {C : PreAbelianCat} (F : EndoFunctor C) (A B : C.Obj) :
    C.Hom (crossEffectObj F A B) (F.obj (C.biprod A B)) :=
  C.kerMap (crossProj F A B)

/-- The composite `F(A|A) -> F(A + A) -> F(A)` whose cokernel is `F^add(A)`. -/
def additivizationRel {C : PreAbelianCat} (F : EndoFunctor C) (A : C.Obj) :
    C.Hom (crossEffectObj F A A) (F.obj A) :=
  C.comp (F.map (nabla C A)) (crossEffectInc F A A)

/-- The universal property of the additivization `(Fadd, q)` of `F`:
    `Fadd` is additive and every natural transformation `F => H` into an
    additive functor `H` factors uniquely through `q : F => Fadd`. -/
def IsUniversalAdditivization {C : PreAbelianCat} (F Fadd : EndoFunctor C)
    (q : NatTrans F Fadd) : Prop :=
  IsAdditive Fadd ∧
  ∀ (H : EndoFunctor C), IsAdditive H → ∀ (α : NatTrans F H),
    ∃ β : NatTrans Fadd H, NatTrans.comp β q = α ∧
      ∀ β' : NatTrans Fadd H, NatTrans.comp β' q = α → β' = β

/-- Main theorem for MO 362283 (Additivization of functors in an abelian
    monoidal category, Baues-Jibladze-Tonks Lemma 2.9):
    (1) Every reduced endofunctor `F` has a universal additivization `F^add`
        realized objectwise as `coker(F(A|A) -> F(A + A) -> F(A))`.
    (2) If `G1, G2` are reduced endofunctors and `G1` preserves reflexive
        coequalizers (without requiring `G1` to be additive), then the
        composite `G1^add o G2^add` is canonically the universal additivization
        of `G1 o G2` (and hence naturally isomorphic to `(G1 o G2)^add`).
    (3) Any endofunctor preserving all cokernels is automatically reduced and
        additive (resolving Remark 2).
    (4) For any (possibly non-reduced) endofunctor `F`, `F(0|0)` is a zero
        object and `F(0) -> coker(F(0|0) -> F(0))` is an isomorphism, while
        its reduction `Fbar(A) = coker(F(0) -> F(A))` is a reduced endofunctor
        splitting `F(A) ≅ F(0) + Fbar(A)` (resolving Remark 1). -/
theorem main :
    ∀ (C : PreAbelianCat),
    (∀ (F : EndoFunctor C), IsReduced F →
      ∃ (Fadd : EndoFunctor C) (q : NatTrans F Fadd),
        (∀ A : C.Obj, IsCoker C (additivizationRel F A) (q.app A)) ∧
        IsUniversalAdditivization F Fadd q) ∧
    (∀ (G1 G2 G1a G2a : EndoFunctor C)
       (q1 : NatTrans G1 G1a) (q2 : NatTrans G2 G2a),
      IsReduced G1 → IsReduced G2 → PreservesReflCoequalizers G1 →
      (∀ A : C.Obj, IsCoker C (additivizationRel G1 A) (q1.app A)) →
      (∀ A : C.Obj, IsCoker C (additivizationRel G2 A) (q2.app A)) →
      IsAdditive G1a → IsAdditive G2a →
      IsUniversalAdditivization (EndoFunctor.comp G1 G2) (EndoFunctor.comp G1a G2a)
        (NatTrans.comp (NatTrans.whiskerRight q1 G2a) (NatTrans.whiskerLeft G1 q2))) ∧
    (∀ (G : EndoFunctor C), PreservesCokernels G → IsReduced G ∧ IsAdditive G) ∧
    (∀ (F : EndoFunctor C),
      IsZeroObj C (crossEffectObj F C.zeroObj C.zeroObj) ∧
      IsIso C (C.cokerMap (additivizationRel F C.zeroObj)) ∧
      ∃ (Fbar : EndoFunctor C) (p : NatTrans F Fbar),
        IsReduced Fbar ∧
        ∀ A : C.Obj,
          IsCoker C (F.map (C.zero (X := C.zeroObj) (Y := A))) (p.app A) ∧
          IsIso C (prodLift C (F.map (C.zero (X := A) (Y := C.zeroObj))) (p.app A))) := by
  sorry

end OMA.S_mo_362283
